/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import Mathlib

/-!
# Potential outcomes, and what it means to be observed

The definitional layer every identification argument in this library is stated over.
Two types carry the whole idea:

* `Observed` — what an analyst has: who was treated, and one realized outcome per
  period. The potential outcomes are **absent from this type**, and that absence is
  the entire content of an identification claim.
* `Model` — the counterfactual object behind the data: an outcome for every unit
  under every arm, of which exactly one is ever realized.

An estimand is a function of a `Model`. An estimator is a function of *the law of
the observables*: the pushforward of the realized data along the population
measure, a measure on `ℝ × ℝ × Bool` — a sample space `Ω` never touches.
*Identification* is a theorem equating the two. Because the two carriers are types
rather than comments, an estimator cannot quietly consult a counterfactual — and
cannot quietly consult the population either: both failures are blocked by
elaboration rather than asserted in prose.

The layering is deliberate. `Observed` is the realized data as functions on `Ω`;
`Model.observedLaw` is the law those functions induce. Estimators are written
against the second, so their signature says what identification claims: dependence
on the data distribution and nothing else.

## Main definitions

* `Econometrics.Observed`, `Econometrics.Model`, `Econometrics.Model.observed`
* `Econometrics.Model.observedTriple`, `Econometrics.Model.observedLaw` — the
  realized data and the law it induces
* `Econometrics.condMean` — the mean of a function on a sub-population
* `Econometrics.condMeanLaw` — the mean of one assignment group, read off the law
* `Econometrics.Model.att` — the average treatment effect on the treated
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace Econometrics

variable {Ω : Type*}

/-- The two periods of a panel design: before and after the intervention. -/
inductive Period
  | pre
  | post

/-- What the analyst sees: a treated sub-population and one realized outcome path
per period.

The potential outcomes are deliberately not fields of this structure. An estimator
is a function of `Observed`, an estimand is a function of `Model`, and an
identification theorem equates them; keeping the two types apart is what makes that
statement mean anything. -/
structure Observed (Ω : Type*) where
  /-- the treated sub-population -/
  treated : Set Ω
  /-- the outcome actually realized in each period -/
  outcome : Period → Ω → ℝ

/-- A two-period potential-outcome model: `Y d t ω` is the outcome unit `ω` would
realize in period `t` under treatment arm `d`. At most one arm per unit is ever
realized, which is why identification needs an argument. -/
structure Model (Ω : Type*) where
  /-- the treated sub-population -/
  treated : Set Ω
  /-- `Y d t` is the period-`t` outcome under arm `d` -/
  Y : Bool → Period → Ω → ℝ

namespace Model

variable (m : Model Ω)

/-- The data a model generates under the panel realization rule: nobody is treated
before the intervention, so every unit's pre-period outcome is its untreated
potential outcome, and in the post period each unit realizes the arm it was
assigned.

Written with `Set.indicator` rather than an `if`, so no decidability instance on
membership is needed and the two branches are literally disjoint summands. -/
noncomputable def observed : Observed Ω where
  treated := m.treated
  outcome := fun
    | .pre => m.Y false .pre
    | .post => m.treated.indicator (m.Y true .post)
        + m.treatedᶜ.indicator (m.Y false .post)

@[simp] lemma observed_treated : m.observed.treated = m.treated := rfl

@[simp] lemma observed_outcome_pre : m.observed.outcome .pre = m.Y false .pre := rfl

lemma observed_outcome_post :
    m.observed.outcome .post =
      m.treated.indicator (m.Y true .post) + m.treatedᶜ.indicator (m.Y false .post) :=
  rfl

end Model

section Mean

variable [MeasurableSpace Ω]

/-- The mean of `f` on the sub-population `s`: the integral of `f` against `μ`
conditioned on `s`. Every identification statement below is an equation between
these. -/
noncomputable def condMean (μ : Measure Ω) (s : Set Ω) (f : Ω → ℝ) : ℝ :=
  ∫ ω, f ω ∂(μ[|s])

lemma condMean_congr_ae {μ : Measure Ω} {s : Set Ω} {f g : Ω → ℝ}
    (h : f =ᵐ[μ[|s]] g) : condMean μ s f = condMean μ s g :=
  integral_congr_ae h

/-- A conditional mean is additive on differences, given integrability against the
conditioned measure. `Integrable.cond` below turns an ordinary integrability
hypothesis into this one. -/
lemma condMean_sub {μ : Measure Ω} {s : Set Ω} {f g : Ω → ℝ}
    (hf : Integrable f (μ[|s])) (hg : Integrable g (μ[|s])) :
    condMean μ s (f - g) = condMean μ s f - condMean μ s g :=
  integral_sub hf hg

/-- The average treatment effect on the treated: the mean, over the treated
sub-population, of the difference between the two post-period potential outcomes.

This is a function of the `Model`, not of `Observed` — its value depends on the
counterfactual `Y false .post` for treated units, which is never realized. -/
noncomputable def Model.att (m : Model Ω) (μ : Measure Ω) : ℝ :=
  condMean μ m.treated (m.Y true .post - m.Y false .post)

end Mean

/-! ### The law of the observables

The carrier estimators consume. `condMean` integrates against measures on `Ω` —
the space the counterfactuals live on — so a functional written against it could
in principle depend on more than the data. This section moves the observable side
onto the pushforward of the realized data, a measure on a sample space that has no
`Ω` in it, where there is nothing else to depend on.

Degeneracy is handled exactly as `condMean` handles it, by the same lemma: a group
carrying zero probability contributes a zero mean, because `ProbabilityTheory.cond`
degenerates to the zero measure — no positivity hypothesis is ever spent. -/

section Law

variable [MeasurableSpace Ω]

/-- The realized data point: the realized outcome pair (pre, post) together with
the assignment. The pushforward of this triple is the law of the observables.

The assignment coordinate is `decide (ω ∈ treated)` rather than an `if`, keeping
the definition instance-free; its measurability is
`measurable_decide_mem` below. -/
noncomputable def Model.observedTriple (m : Model Ω) : Ω → ℝ × ℝ × Bool :=
  fun ω ↦ (m.Y false .pre ω, m.observed.outcome .post ω, decide (ω ∈ m.treated))

/-- The law of the observables: the pushforward of the realized triple along `μ`.

Defined for every model and measure. `Measure.map` sends a realization that is not
a random element (not `AEMeasurable`) to the zero measure instead of failing; it
is the downstream theorem's hypotheses that make the triple a random element, and
where they fail this degrades honestly rather than erroring. No regularity
assumption is spent here. -/
noncomputable def Model.observedLaw (m : Model Ω) (μ : Measure Ω) :
    Measure (ℝ × ℝ × Bool) :=
  μ.map m.observedTriple

/-- Measurability of a membership test into `Bool`. Field-neutral and absent from
Mathlib at the pin — a `ForMathlib/` candidate alongside `Integrable.cond`. -/
private lemma measurable_decide_mem {α : Type*} [MeasurableSpace α] {s : Set α}
    (hs : MeasurableSet s) : Measurable fun x ↦ decide (x ∈ s) := by
  have h : (fun x ↦ decide (x ∈ s)) = s.piecewise (fun _ ↦ true) (fun _ ↦ false) := by
    funext x
    by_cases hx : x ∈ s <;> simp [hx]
  rw [h]
  exact Measurable.piecewise measurable_const measurable_const hs

/-- The mean over one assignment group, read off the joint law: `k` reads the
realized outcome pair (pre, post), and conditioning happens on the fiber of the
assignment coordinate — inside the data's sample space, not on `Ω`. -/
noncomputable def condMeanLaw (ν : Measure (ℝ × ℝ × Bool)) (b : Bool)
    (k : ℝ → ℝ → ℝ) : ℝ :=
  ∫ x, k x.1 x.2.1 ∂(ν[{y : ℝ × ℝ × Bool | y.2.2 = b}])

lemma groupSet_measurable (b : Bool) :
    MeasurableSet ({y : ℝ × ℝ × Bool | y.2.2 = b} : Set _) :=
  (measurableSet_singleton b).preimage (measurable_snd.comp measurable_snd)

/-- Group means computed from a pushforward are group means on the population:
conditioning commutes with pushing forward. This is the bridge an identification
theorem crosses — it is what lets an estimator written against the law be compared
with an estimand written against the population measure. No measurability is
required of the fiber itself; `AEMeasurable f μ` is all the transfer consumes. -/
lemma condMeanLaw_map {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℝ × ℝ × Bool}
    {μ : Measure Ω} (hf : AEMeasurable f μ) (b : Bool) (k : ℝ → ℝ → ℝ)
    (hg : AEStronglyMeasurable
      (fun y : ℝ × ℝ × Bool => k y.1 y.2.1) (μ.map f)) :
    condMeanLaw (μ.map f) b k
      = condMean μ {ω | (f ω).2.2 = b} fun ω ↦ k (f ω).1 (f ω).2.1 := by
  have hpre : ({y : ℝ × ℝ × Bool | y.2.2 = b} : Set _).preimage f
      = {ω | (f ω).2.2 = b} := rfl
  rw [condMeanLaw, ProbabilityTheory.cond, integral_smul_measure,
    Measure.map_apply_of_aemeasurable hf (groupSet_measurable b),
    setIntegral_map (groupSet_measurable b) hg hf]
  rw [condMean, ProbabilityTheory.cond, integral_smul_measure]
  rfl

/-- The realization of a model is a random element whenever the identification
theorem's hypotheses hold: integrability of the three potential outcomes that
appear supplies the a.e.-measurability of their coordinates, and measurability of
the treated set does the assignment coordinate. This is why `observedLaw` spends
no regularity hypothesis — where the hypotheses fail, the law degrades honestly to
the zero measure instead of erroring, and statements about it stay well-posed. -/
lemma Model.aemeasurable_observedTriple (m : Model Ω) {μ : Measure Ω}
    (hT : MeasurableSet m.treated)
    (h₁ : Integrable (m.Y true .post) μ)
    (h₀ : Integrable (m.Y false .post) μ)
    (hpre : Integrable (m.Y false .pre) μ) :
    AEMeasurable m.observedTriple μ := by
  have find (X : Ω → ℝ) (hX : Integrable X μ) (s : Set Ω) (hs : MeasurableSet s) :
      AEMeasurable (s.indicator X) μ :=
    (aemeasurable_indicator_iff hs).2 (hX.aemeasurable.mono_measure Measure.restrict_le_self)
  have hpost : AEMeasurable (m.observed.outcome .post) μ := by
    rw [Model.observed_outcome_post]
    exact AEMeasurable.add (find (m.Y true .post) h₁ m.treated hT)
      (find (m.Y false .post) h₀ m.treatedᶜ hT.compl)
  show AEMeasurable
    (fun ω ↦ ((m.Y false .pre ω, m.observed.outcome .post ω), decide (ω ∈ m.treated))) μ
  exact AEMeasurable.prodMk (AEMeasurable.prodMk hpre.aemeasurable hpost)
    (measurable_decide_mem hT).aemeasurable

end Law

end Econometrics
