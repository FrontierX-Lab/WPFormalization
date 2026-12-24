import Papers.WP.Proof.Geometry.ActualFirstVerticalReturnGeometry
import Papers.WP.Proof.Geometry.ActualFiniteAreaVerticalRays

/-! Almost-everywhere existence of the first return on a finite-area surface. -/

noncomputable section
set_option autoImplicit false

namespace WP.Geometry.HyperbolicGaps

open MeasureTheory Set HyperbolicModel HyperbolicCusps HyperbolicMargulis
open HyperbolicModel.Axial.AxisClassification
open scoped UpperHalfPlane MatrixGroups ENNReal

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

theorem unitCusp_ae_firstVerticalReturn (hf : OrbitSurface.area Γ univ ≠ ⊤)
    (hn : ¬IsCyclic Γ) (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ)
    (hu : inFrame 1 γ = unipotent 1 ∨ inFrame 1 γ = -unipotent 1) :
    ∀ᵐ x : ℝ ∂volume, ∃ z : ℍ, firstVerticalReturn Γ x z := by
  have he : ∀ᵐ x : ℝ ∂volume, ¬verticalInjective Γ x := by
    rw [ae_iff]
    simpa only [not_not] using verticalInjective_null_of_noncyclic Γ hf hn
  exact he.mono fun _ hx => unitCusp_firstVerticalReturn Γ γ hγ hu hx

end WP.Geometry.HyperbolicGaps
