import Papers.WP.Proof.Geometry.FiniteDeepCuspBoundary

/-! A literal noncompact finite-area quotient must have a genuine primitive
cusp. This follows from compactness of its original parabolic truncation. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.Geometry.HyperbolicCusps

open HyperbolicModel

/-- A cusp-less finite-area surface equals its original compact truncation. -/
theorem exists_primitiveParabolic_of_actual_finite_area_noncompact
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ univ ≠ ⊤)
    (hnc : ¬ IsCompact (univ : Set (OrbitSurface Γ))) :
    Nonempty (primitiveParabolics Γ) := by
  rcases isEmpty_or_nonempty (primitiveParabolics Γ) with hEmpty | hNonempty
  · let _ : IsEmpty (primitiveParabolics Γ) := hEmpty
    let _ : IsEmpty (ParabolicCuspClass Γ) :=
      ⟨fun c => Quotient.inductionOn c (fun γ => isEmptyElim γ)⟩
    have hCompact := isCompact_deepParabolicTruncation Γ hf (1 / 4) (by norm_num)
    apply False.elim (hnc ?_)
    simpa [deepParabolicTruncation, parabolicThinPart_eq_cuspClassRegions] using hCompact
  · exact hNonempty

end WP.Geometry.HyperbolicCusps
