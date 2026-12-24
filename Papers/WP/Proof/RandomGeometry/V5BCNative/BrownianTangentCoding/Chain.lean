import Mathlib

/-! The chain infimum for the Brownian-map and Brownian-plane quotient
metrics. Zero-cost edges allow changing representatives of the same
lifetime-tree point. Positive-cost edges are exactly the label costs
between coding times, before taking the infimum over representatives. -/

noncomputable section
set_option autoImplicit false
open scoped ENNReal

namespace WP.V5.Brownian.TangentCoding

variable {A : Type*} (R : A → A → Prop) (cost : A → A → ℝ≥0∞)

/-- Reflexivity, concatenation, and reversal of the two actual moves. -/
inductive CodeChain : A → A → ℝ≥0∞ → Prop
  | nil (x : A) : CodeChain x x 0
  | sameTreePoint {x y : A} : R x y → CodeChain x y 0
  | labelLeg (x y : A) : CodeChain x y (cost x y)
  | concat {x y z : A} {r s : ℝ≥0∞} : CodeChain x y r → CodeChain y z s → CodeChain x z (r+s)
  | reverse {x y : A} {r : ℝ≥0∞} : CodeChain x y r → CodeChain y x r

def chainEDistance (x y : A) : ℝ≥0∞ :=
  ⨅ r, ⨅ (_ : CodeChain R cost x y r), r

theorem chainEDistance_le {x y : A} {r : ℝ≥0∞} (h : CodeChain R cost x y r) :
    chainEDistance R cost x y ≤ r :=
  iInf_le_of_le r (iInf_le_of_le h le_rfl)

theorem chainEDistance_le_labelCost (x y : A) : chainEDistance R cost x y ≤ cost x y :=
  chainEDistance_le R cost (CodeChain.labelLeg x y)

theorem chainEDistance_zero_of_tree_same {x y : A} (h : R x y) :
    chainEDistance R cost x y = 0 :=
  le_antisymm (chainEDistance_le R cost (CodeChain.sameTreePoint h)) bot_le

/-- The formulas give a pseudometric before the zero-distance quotient. -/
@[instance_reducible] def codePremetric : PseudoEMetricSpace A where
  edist := chainEDistance R cost
  edist_self x := le_antisymm (chainEDistance_le R cost (CodeChain.nil x)) bot_le
  edist_comm x y := by
    apply le_antisymm <;> apply le_iInf₂ <;> intro r h
    all_goals exact chainEDistance_le R cost (CodeChain.reverse h)
  edist_triangle x y z := by
    change chainEDistance R cost x z ≤
      (⨅ r, ⨅ (_ : CodeChain R cost x y r), r) + (⨅ s, ⨅ (_ : CodeChain R cost y z s), s)
    rw [ENNReal.iInf_add]
    refine le_iInf fun r => ?_
    rw [ENNReal.iInf_add]
    refine le_iInf fun hr => ?_
    rw [ENNReal.add_iInf]
    refine le_iInf fun s => ?_
    rw [ENNReal.add_iInf]
    exact le_iInf fun hs => chainEDistance_le R cost (CodeChain.concat hr hs)

/-- Characterization of the actual chain infimum as the largest
pseudometric dominated by the label costs and identifying the same tree
points. The cost may already be the infimum over original representatives. -/
theorem le_chainEDistance (m : PseudoEMetricSpace A)
    (hTree : ∀ x y, R x y → @edist A m.toEDist x y = 0)
    (hLabel : ∀ x y, @edist A m.toEDist x y ≤ cost x y) (x y : A) :
    @edist A m.toEDist x y ≤ chainEDistance R cost x y := by
  let _ : PseudoEMetricSpace A := m
  apply le_iInf₂
  intro r h
  induction h with
  | nil x => exact (edist_self x).le
  | sameTreePoint h => exact (hTree _ _ h).le
  | labelLeg x y => exact hLabel x y
  | concat _ _ h₁ h₂ => exact (edist_triangle _ _ _).trans (add_le_add h₁ h₂)
  | reverse _ h => simpa only [edist_comm] using h

@[instance_reducible] def codeMetric (hFin : ∀ x y, cost x y ≠ ⊤) : PseudoMetricSpace A :=
  let _ := codePremetric R cost
  PseudoEMetricSpace.toPseudoMetricSpace
    (fun x y => ne_of_lt ((chainEDistance_le_labelCost R cost x y).trans_lt (lt_top_iff_ne_top.mpr (hFin x y))))

def CodeQuotient (hFin : ∀ x y, cost x y ≠ ⊤) :=
  @SeparationQuotient A (codeMetric R cost hFin).toUniformSpace.toTopologicalSpace

instance (hFin : ∀ x y, cost x y ≠ ⊤) : MetricSpace (CodeQuotient R cost hFin) :=
  @SeparationQuotient.instMetricSpace A (codeMetric R cost hFin)

instance (hFin : ∀ x y, cost x y ≠ ⊤) : MeasurableSpace (CodeQuotient R cost hFin) :=
  borel (CodeQuotient R cost hFin)

instance (hFin : ∀ x y, cost x y ≠ ⊤) : BorelSpace (CodeQuotient R cost hFin) := ⟨rfl⟩

def codeProjection (hFin : ∀ x y, cost x y ≠ ⊤) : A → CodeQuotient R cost hFin :=
  @SeparationQuotient.mk A (codeMetric R cost hFin).toUniformSpace.toTopologicalSpace

theorem codeProjection_surjective (hFin : ∀ x y, cost x y ≠ ⊤) :
    Function.Surjective (codeProjection R cost hFin) :=
  @SeparationQuotient.surjective_mk A (codeMetric R cost hFin).toUniformSpace.toTopologicalSpace

theorem codeProjection_dist (hFin : ∀ x y, cost x y ≠ ⊤) (x y : A) :
    dist (codeProjection R cost hFin x) (codeProjection R cost hFin y) =
      (chainEDistance R cost x y).toReal := rfl

theorem codeProjection_dist_le (hFin : ∀ x y, cost x y ≠ ⊤) (x y : A) :
    dist (codeProjection R cost hFin x) (codeProjection R cost hFin y) ≤ (cost x y).toReal :=
  ENNReal.toReal_mono (hFin x y) (chainEDistance_le_labelCost R cost x y)

end WP.V5.Brownian.TangentCoding
