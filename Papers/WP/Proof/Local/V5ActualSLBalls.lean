import Papers.WP.Proof.Geometry.HyperbolicMeasure

/-! Restricted ambient measured balls on the already constructed actual SL₂
orbit surface. These are concrete objects, not an interface with prescribed
local statistics. Their common Borel moduli space up to pointed measured
isometry, and comparison with all PSL₂ groups, remain unconstructed. -/

noncomputable section
open scoped UpperHalfPlane MatrixGroups
open Set Metric MeasureTheory
open WP.Geometry.HyperbolicModel

namespace WP.V5.Local
variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Conditional area-root law on this exact concrete surface. The frame-angle
fiber law and WP mixture are separate constructions, not fields supplied here. -/
def areaRootLaw : Measure (OrbitSurface Γ) :=
  (OrbitSurface.area Γ Set.univ)⁻¹ • OrbitSurface.area Γ

theorem areaRootLaw_isProbability
    (hf : OrbitSurface.area Γ Set.univ ≠ ⊤)
    (hp : OrbitSurface.area Γ Set.univ ≠ 0) :
    IsProbabilityMeasure (areaRootLaw Γ) := by
  constructor
  change (OrbitSurface.area Γ Set.univ)⁻¹ * OrbitSurface.area Γ Set.univ = 1
  exact ENNReal.inv_mul_cancel hp hf

/-- Actual closed ball with the subtype metric inherited from the whole quotient. -/
abbrev AmbientBall (o : OrbitSurface Γ) (r : ℝ) := Metric.closedBall o r

/-- Restriction of the actual quotient area to the ball, expressed on its subtype. -/
def ambientBallArea (o : OrbitSurface Γ) (r : ℝ) : Measure (AmbientBall Γ o r) :=
  (OrbitSurface.area Γ).comap Subtype.val

/-- The actual root lies in the closed ball precisely for a nonnegative radius. -/
def ambientBallRoot (o : OrbitSurface Γ) (r : ℝ) (hr : 0 ≤ r) : AmbientBall Γ o r :=
  ⟨o, by simp [Metric.mem_closedBall, hr]⟩

/-- A concrete pointed measured isometry between two such restricted ambient balls. -/
structure AmbientBallEquiv
    (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (o : OrbitSurface Γ) (p : OrbitSurface Δ) (r : ℝ) (hr : 0 ≤ r) where
  isometry : AmbientBall Γ o r ≃ᵢ AmbientBall Δ p r
  root : isometry (ambientBallRoot Γ o r hr) = ambientBallRoot Δ p r hr
  area : MeasurePreserving isometry (ambientBallArea Γ o r) (ambientBallArea Δ p r)

end WP.V5.Local
