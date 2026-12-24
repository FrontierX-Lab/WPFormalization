import Papers.WP.Proof.Spectral.Cusps.CuspSplit
import Papers.WP.Proof.Local.PrimitiveWindowDefinitions

/-! A fixed compact horocycle band evaluated in a projective frame. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Task2.CriticalMoving.Cusps

open Set MeasureTheory WP.V5.Local WP.Geometry.HyperbolicModel
open scoped UpperHalfPlane MatrixGroups

/-- The flat strip average at unit width and heights from one to two. -/
def cuspBandValue (Γ : Subgroup SL(2, ℝ)) (c : PSL2) (f : ActualPDE.Surface Γ → ℂ) : ℂ :=
  ∫ y in Icc (1 : ℝ) 2, ∫ x in Icc (0 : ℝ) 1,
    if hy : 0 < y then f (OrbitSurface.projection Γ (c • upperPoint x ⟨y, hy⟩)) else 0

end WP.V5.Task2.CriticalMoving.Cusps
