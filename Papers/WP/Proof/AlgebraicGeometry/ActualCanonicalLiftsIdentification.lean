import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalLiftIsomorphism
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalLocalIdealDualChange

/-! Compare two marked lifts over isomorphic retained curves, using the
actual change of the relative symmetric projectivization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S X Y X' Y' : Scheme.{0}} [IsLocallyNoetherian Y] [IsLocallyNoetherian Y']
    [IsAffineHom (pullback.diagonal (terminal.from Y))]
    [IsAffineHom (pullback.diagonal (terminal.from Y'))]
    {σ : S ⟶ X} [IsClosedImmersion σ] {c : X ⟶ Y} [IsClosedImmersion (σ ≫ c)]
    {τ : S ⟶ X'} [IsClosedImmersion τ] {d : X' ⟶ Y'} [IsClosedImmersion (τ ≫ d)]
    (L : ActualMarkedIdealDualLift σ c) (K : ActualMarkedIdealDualLift τ d)
    [IsIso L.hom] [IsIso K.hom] {v : Y ⟶ Y'} [IsIso v]

include L K in
/-- The original contraction and marking are both preserved. The comparison
does not require common affine coordinates on the two families. -/
theorem ActualMarkedIdealDualLift.identification
    (H : ActualMarkedDualGroundChange (τ ≫ d) (σ ≫ c) v (𝟙 _)) :
    ∃ e : X ≅ X', e.hom ≫ d = c ≫ v ∧ σ ≫ e.hom = τ := by
  let _ : IsIso H.hom := H.square.isIso_fst_of_isIso inferInstance
  let e := asIso L.hom ≪≫ asIso H.hom ≪≫ (asIso K.hom).symm
  have he : e.hom ≫ K.hom = L.hom ≫ H.hom := by
    change (L.hom ≫ H.hom ≫ inv K.hom) ≫ K.hom = _
    rw [Category.assoc,Category.assoc,IsIso.inv_hom_id,Category.comp_id]
  refine ⟨e,?_,?_⟩
  · rw [← K.contracts,← Category.assoc,he,Category.assoc,H.square.w,← Category.assoc,L.contracts]
  · let U := fun _ : Unit => K.B
    let V := fun _ : Unit => L.B
    have hU (x : S) : ∃ i, (τ ≫ d) x ∈ (U i).val :=
      ⟨(), show x ∈ (τ ≫ d) ⁻¹ᵁ K.B.val by rw [K.covers]; exact trivial⟩
    have hV (x : S) : ∃ i, (σ ≫ c) x ∈ (V i).val :=
      ⟨(), show x ∈ (σ ≫ c) ⁻¹ᵁ L.B.val by rw [L.covers]; exact trivial⟩
    apply (cancel_mono K.hom).mp
    rw [Category.assoc,he,← Category.assoc,L.marked V hV (fun _ => L.coords.e),
      K.marked U hU (fun _ => K.coords.e),
      H.marked U hU (fun _ => K.coords.e) V hV (fun _ => L.coords.e),Category.id_comp]

end WP.AlgebraicGeometry.MarkedCurves
