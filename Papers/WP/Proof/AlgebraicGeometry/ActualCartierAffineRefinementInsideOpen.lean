import Papers.WP.Proof.AlgebraicGeometry.ActualCartierIdealLocalEquations
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineOverlapCompositeGround
import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeCanonicalModuleFrame
import Papers.WP.Proof.AlgebraicGeometry.ActualPrincipalIdealHomScalarChange

/-! The actual principal Cartier equations can be restricted inside
any prescribed open while retaining their true affine coefficients. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X : Scheme.{0}} (I : X.IdealSheafData)

set_option maxHeartbeats 1400000 in
-- Choose the actual affine refinement in the prescribed intersection and restrict the literal regular equation.
/-- The genuine effective Cartier equations furnish a principal
regular affine neighborhood inside any prescribed original open. -/
theorem exists_actualCartierAffineRefinementInsideOpen
    (h : ∀ x : X, ∃ (U : X.affineOpens) (r : Γ(X, U.val)),
      x ∈ U.val ∧ I.ideal U = Ideal.span {r} ∧ r ∈ nonZeroDivisorsRight Γ(X, U.val))
    {x : X} {W : X.Opens} (hx : x ∈ W) :
    ∃ (U : X.affineOpens) (r : Γ(X, U.val)),
      x ∈ U.val ∧ U.val ≤ W ∧ I.ideal U = Ideal.span {r} ∧ IsRegular r := by
  obtain ⟨V, a, hV, ha, hReg⟩ := h x
  obtain ⟨U, hU, hPt, hUV⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ V.val ⊓ W from ⟨hV, hx⟩)
  let p : U ≤ V.val := fun _ hz ↦ (hUV hz).1
  let r := (X.presheaf.map (homOfLE p).op).hom
  let _ := r.toAlgebra
  have hr : r.Etale := by
    let f := actualAffineSubopenMap V.property hU p
    have hf : f = Spec.map (CommRingCat.ofHom r) :=
      ActualRelativeCanonicalModuleFrame.actualAffineSubopenMap_eq_Spec_map V.property hU p
    exact (HasRingHomProperty.Spec_iff (P := @Etale)).mp
      (hf ▸ inferInstanceAs (Etale f))
  let _ : Algebra.Etale Γ(X, V.val) Γ(X, U) := hr
  have hT : I.ideal ⟨U, hU⟩ = Ideal.span {r a} := by
    rw [← I.map_ideal (U := ⟨U, hU⟩) p, ha]
    change (Ideal.span {a}).map r = _
    rw [Ideal.map_span, Set.image_singleton]
  have hA : IsRegular a := by
    have hp := isRightRegular_iff_mem_nonZeroDivisorsRight.mpr hReg
    exact ⟨hp.left_of_commute (fun _ ↦ Commute.all _ _), hp⟩
  exact ⟨⟨U, hU⟩, r a, hPt, fun _ hz ↦ (hUV hz).2, hT,
    actualRegularPrincipalEquation_algebraMap Γ(X, V.val) a hA Γ(X, U)⟩

end WP.AlgebraicGeometry.MarkedCurves
