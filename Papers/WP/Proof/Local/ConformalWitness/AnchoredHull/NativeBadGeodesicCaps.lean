import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.OriginalSmoothHullCap

/-! A bad cap is a genuine finite side of a simple waist in the original
quotient, with the exact length to area inequality of X.3 and X.4. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel
open PrimitiveAxisBridge
open WP.V5.Stage1.CyclicMetric

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

/-- The physical bad caps in the original ambient quotient, counted as
subsets independently of the chosen oriented representative or side point. -/
def nativeBadGeodesicCaps (h : ℝ) : Set (Set (OrbitSurface Δ)) :=
  {C | (OrbitSurface.area Δ) C ≠ ⊤ ∧
    (Measure.hausdorffMeasure 1 (frontier C)).toReal ≤ h * ((OrbitSurface.area Δ) C).toReal ∧
    ∃ c : Classes.Primitive Δ,
      InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis) (Ico 0 (Classes.length Δ c)) ∧
      ∃ z ∉ Classes.trace Δ c, C = closure (connectedComponentIn (Classes.trace Δ c)ᶜ z) ∧
        frontier C = Classes.trace Δ c}

end WP.V5.Local.ConformalWitness.AnchoredHull
