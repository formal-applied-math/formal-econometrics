/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import Econometrics.Identification.PotentialOutcomes

/-!
# Difference-in-differences: parallel trends identifies the ATT

The average treatment effect on the treated is a functional of counterfactuals — it
asks what treated units *would have* done untreated, which is never observed. Under
parallel trends it nevertheless equals a contrast computed from the joint law of the
realized data alone.

That is the whole shape of an identification theorem, and here it is literally the
shape of the statement: `Model.att` takes a `Model` and the population measure;
`didContrast` takes a measure on `ℝ × ℝ × Bool` — the sample space of the data, in
which `Ω` never appears. The theorem equates them, and the types carry the claim:
the contrast cannot read a counterfactual because no counterfactual exists in its
signature at all.

## Main results

* `Econometrics.Model.ParallelTrends` — the identifying restriction
* `Econometrics.didContrast` — the estimand's observable twin, carried by the law
* `Econometrics.Model.att_eq_didContrast` — the identification theorem

## Scope

Two periods, two groups, a binary treatment, and no covariates. Conditional parallel
trends, staggered adoption, repeated cross sections, and the negative results on
two-way fixed-effects estimators under heterogeneous timing are all outside it.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

/-! ### An integrability transfer

Conditioning on an event rescales a restriction, so it cannot create integrability
problems. Mathlib has `Integrable.restrict` and `Integrable.smul_measure` but not
their composition through `ProbabilityTheory.cond`; this is the one adapter lemma
the probe needed, and it is field-neutral — a `ForMathlib/` candidate rather than an
econometrics lemma, which is why it is declared in Mathlib's own namespace. -/

namespace MeasureTheory

/-- Integrability survives conditioning on an event: `μ[|s]` is a scalar multiple of
`μ.restrict s`, and neither operation can turn a finite integral infinite. -/
theorem Integrable.cond {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℝ} {μ : Measure Ω}
    (hf : Integrable f μ) (s : Set Ω) : Integrable f (μ[|s]) := by
  rcases eq_or_ne (μ s) 0 with hs | hs
  · simp [ProbabilityTheory.cond_eq_zero_of_meas_eq_zero hs]
  · exact hf.restrict.smul_measure (ENNReal.inv_ne_top.2 hs)

end MeasureTheory

namespace Econometrics

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### The identifying restriction and its observable twin -/

/-- **Parallel trends**: in the absence of treatment, both groups would have moved
by the same average amount.

Stated on the untreated potential outcome `Y false` in both groups, so it is a
restriction on counterfactuals — untestable, which is exactly why it has to be
assumed rather than derived. -/
def Model.ParallelTrends (m : Model Ω) (μ : Measure Ω) : Prop :=
  condMean μ m.treated (m.Y false .post - m.Y false .pre)
    = condMean μ m.treatedᶜ (m.Y false .post - m.Y false .pre)

/-- The difference-in-differences contrast: the treated group's before/after change,
minus the control group's, each of the four terms a conditional mean read off the
joint law of the realized data.

There is no `Ω` in the signature. Nothing on the population space — neither the
potential outcomes nor any other feature of `μ` — exists for this functional to
depend on, which is the stronger half of "identified", enforced by elaboration
rather than asserted in prose. -/
noncomputable def didContrast (ν : Measure (ℝ × ℝ × Bool)) : ℝ :=
  (condMeanLaw ν true (fun _ q ↦ q) - condMeanLaw ν true (fun p _ ↦ p))
    - (condMeanLaw ν false (fun _ q ↦ q) - condMeanLaw ν false (fun p _ ↦ p))

end Econometrics

namespace Econometrics

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### What the treated and control groups actually realize -/

/-- On the treated sub-population, the realized post-period outcome *is* the treated
potential outcome — almost everywhere, which is all an integral sees. -/
lemma Model.condMean_observed_post_treated (m : Model Ω) (μ : Measure Ω)
    (hT : MeasurableSet m.treated) :
    condMean μ m.treated (m.observed.outcome .post)
      = condMean μ m.treated (m.Y true .post) :=
  condMean_congr_ae <| (ae_cond_mem hT).mono fun ω hω ↦ by
    simp [Model.observed_outcome_post, Set.indicator_of_mem hω,
      Set.indicator_of_notMem (Set.notMem_compl_iff.2 hω)]

/-- On the control sub-population, the realized post-period outcome is the untreated
potential outcome. -/
lemma Model.condMean_observed_post_control (m : Model Ω) (μ : Measure Ω)
    (hT : MeasurableSet m.treated) :
    condMean μ m.treatedᶜ (m.observed.outcome .post)
      = condMean μ m.treatedᶜ (m.Y false .post) :=
  condMean_congr_ae <| (ae_cond_mem hT.compl).mono fun ω hω ↦ by
    simp [Model.observed_outcome_post, Set.indicator_of_mem hω,
      Set.indicator_of_notMem (Set.notMem_of_mem_compl hω)]

/-- On any assignment group, a law-side mean of a functional of the realized pair is
the population-side conditional mean of that functional: the assignment fiber of the
law *is* the group as a subset of `Ω`, and the law's outcome coordinates *are* the
realized outcomes. Every identification argument here crosses this bridge once,
moving each of the four observable means off `Ω`. -/
private lemma condMeanLaw_observedTriple_aux (m : Model Ω) (μ : Measure Ω)
    (hT : MeasurableSet m.treated)
    (h₁ : Integrable (m.Y true .post) μ)
    (h₀ : Integrable (m.Y false .post) μ)
    (hpre : Integrable (m.Y false .pre) μ)
    (b : Bool) (k : ℝ → ℝ → ℝ) (s : Set Ω)
    (hs : {ω | @decide (ω ∈ m.treated) (Classical.propDecidable _) = b} = s)
    (hg : AEStronglyMeasurable
      (fun y : ℝ × ℝ × Bool => k y.1 y.2.1) (μ.map m.observedTriple)) :
    condMeanLaw (m.observedLaw μ) b k
      = condMean μ s fun ω ↦ k (m.Y false .pre ω) (m.observed.outcome .post ω) := by
  simp only [Model.observedLaw]
  rw [condMeanLaw_map (m.aemeasurable_observedTriple hT h₁ h₀ hpre) b k hg]
  simp only [Model.observedTriple]
  rw [hs]

/-- The law-side pre-period mean on an assignment group is the population
conditional mean of the realized pre outcome. -/
lemma condMeanLaw_pre_observedTriple (m : Model Ω) (μ : Measure Ω)
    (hT : MeasurableSet m.treated)
    (h₁ : Integrable (m.Y true .post) μ)
    (h₀ : Integrable (m.Y false .post) μ)
    (hpre : Integrable (m.Y false .pre) μ)
    (b : Bool) (s : Set Ω)
    (hs : {ω | @decide (ω ∈ m.treated) (Classical.propDecidable _) = b} = s) :
    condMeanLaw (m.observedLaw μ) b (fun p _ ↦ p)
      = condMean μ s (m.Y false .pre) :=
  condMeanLaw_observedTriple_aux m μ hT h₁ h₀ hpre b _ s hs
    measurable_fst.aestronglyMeasurable

/-- The law-side post-period mean on an assignment group is the population
conditional mean of the realized post outcome. -/
lemma condMeanLaw_post_observedTriple (m : Model Ω) (μ : Measure Ω)
    (hT : MeasurableSet m.treated)
    (h₁ : Integrable (m.Y true .post) μ)
    (h₀ : Integrable (m.Y false .post) μ)
    (hpre : Integrable (m.Y false .pre) μ)
    (b : Bool) (s : Set Ω)
    (hs : {ω | @decide (ω ∈ m.treated) (Classical.propDecidable _) = b} = s) :
    condMeanLaw (m.observedLaw μ) b (fun _ q ↦ q)
      = condMean μ s (m.observed.outcome .post) :=
  condMeanLaw_observedTriple_aux m μ hT h₁ h₀ hpre b _ s hs
    (measurable_fst.comp measurable_snd).aestronglyMeasurable

/-! ### Identification -/

/-- **Parallel trends identifies the ATT.** The average treatment effect on the
treated — which reads the counterfactual `Y false .post` on treated units — equals
the difference-in-differences contrast, whose signature contains only the joint law
of the realized data.

Same hypotheses as ever — measurability of the treated set, integrability of the
three potential outcomes that appear, parallel trends — and none spent on the
carrier: the integrabilities double as the statement that the realization is a
random element, so the law is the honest pushforward rather than the zero-measure
fallback (and if `μ` itself is zero, both sides are zero and the theorem holds
vacuously).

The integrability hypotheses are on `μ` itself, not on the conditioned measures:
`Integrable.cond` transfers them, and assuming an outcome has a finite mean is the
weakest form of the assumption an econometrician would actually state. -/
theorem Model.att_eq_didContrast (m : Model Ω) (μ : Measure Ω)
    (hT : MeasurableSet m.treated)
    (h₁ : Integrable (m.Y true .post) μ)
    (h₀ : Integrable (m.Y false .post) μ)
    (hpre : Integrable (m.Y false .pre) μ)
    (hPT : m.ParallelTrends μ) :
    m.att μ = didContrast (m.observedLaw μ) := by
  have key (s : Set Ω) :
      condMean μ s (m.Y false .post - m.Y false .pre)
        = condMean μ s (m.Y false .post) - condMean μ s (m.Y false .pre) :=
    condMean_sub (h₀.cond s) (hpre.cond s)
  rw [Model.ParallelTrends, key, key] at hPT
  have hfibT : {ω | @decide (ω ∈ m.treated) (Classical.propDecidable _) = true}
      = m.treated := by
    ext ω; simp
  have hfibC : {ω | @decide (ω ∈ m.treated) (Classical.propDecidable _) = false}
      = m.treatedᶜ := by
    ext ω; simp [decide_eq_false_iff_not]
  rw [didContrast, Model.att, condMean_sub (h₁.cond _) (h₀.cond _),
    condMeanLaw_post_observedTriple m μ hT h₁ h₀ hpre true m.treated hfibT,
    condMeanLaw_pre_observedTriple m μ hT h₁ h₀ hpre true m.treated hfibT,
    condMeanLaw_post_observedTriple m μ hT h₁ h₀ hpre false m.treatedᶜ hfibC,
    condMeanLaw_pre_observedTriple m μ hT h₁ h₀ hpre false m.treatedᶜ hfibC,
    m.condMean_observed_post_treated μ hT, m.condMean_observed_post_control μ hT]
  linarith

end Econometrics
