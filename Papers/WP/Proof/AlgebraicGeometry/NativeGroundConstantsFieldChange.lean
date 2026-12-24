import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSectionFieldChange
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.RingTheory.Flat.FaithfullyFlat.Descent

/-! Reflection of the original global section constants under ground-field extension. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry.CurveGenus

open WP.Geometry

universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L] {X Y : Scheme.{u}}
variable {p : Y ⟶ Spec (CommRingCat.of L)} {q : X ⟶ Spec (CommRingCat.of K)} {g : Y ⟶ X}
variable (H : IsPullback g p q (Spec.map (CommRingCat.ofHom (algebraMap K L))))

private theorem appLE_top_eq_appTop {X Y : Scheme.{u}} (f : X ⟶ Y)
    (h : (⊤ : X.Opens) ≤ f ⁻¹ᵁ ⊤) : f.appLE ⊤ ⊤ h = f.appTop :=
  f.appLE_eq_app

include H in
/-- The original global section rings make the ground-field pushout. -/
theorem groundConstants_fieldChange_isPushout [IsProper q] :
    IsPushout (GroundSections.constants q) (CommRingCat.ofHom (algebraMap K L))
      g.appTop (GroundSections.constants p) := by
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace q
  let : X.IsSeparated := ⟨by rw [← terminal.comp_from q]; infer_instance⟩
  let f := Spec.map (CommRingCat.ofHom (algebraMap K L))
  let : Flat f := inferInstance
  have hT : (⊤ : (Spec (CommRingCat.of L)).Opens) ≤ f ⁻¹ᵁ ⊤ := by simp [f]
  have hX : (⊤ : X.Opens) ≤ q ⁻¹ᵁ ⊤ := by simp
  have hY : (⊤ : Y.Opens) = g ⁻¹ᵁ ⊤ ⊓ p ⁻¹ᵁ ⊤ := by simp
  have hIso := isIso_pushoutSection_of_isQuasiSeparated_of_flat_right H hT hX hY
    (isAffineOpen_top _) (isAffineOpen_top _) (by exact isCompact_univ)
      (by exact isQuasiSeparated_univ)
  have h := (isIso_pushoutSection_iff H hT hX hY).mp hIso
  have hr : IsPushout q.appTop f.appTop g.appTop p.appTop := by
    simp only [appLE_top_eq_appTop] at h
    exact h
  refine hr.of_iso (Scheme.ΓSpecIso (CommRingCat.of K)) (Iso.refl _)
    (Scheme.ΓSpecIso (CommRingCat.of L)) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp [GroundSections.constants]
  · exact Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap K L))
  · simp
  · simp [GroundSections.constants]

include H in
/-- Bijectivity of the constants map descends through the actual ground-field extension. -/
theorem groundConstants_bijective_of_fieldChange [IsProper q]
    (hp : Function.Bijective (GroundSections.constants p)) :
    Function.Bijective (GroundSections.constants q) := by
  let := GroundSections.groundAlgebra q
  have : Module.FaithfullyFlat K L := inferInstance
  let T := CommRingCat.isPushout_tensorProduct K L Γ(X, ⊤)
  let P := (groundConstants_fieldChange_isPushout H).flip
  let e := (T.isoIsPushout _ _ P).commRingCatIsoToRingEquiv
  have hc : (⇑e ∘ ⇑(algebraMap L (L ⊗[K] Γ(X, ⊤)))) = GroundSections.constants p := by
    funext a
    exact congrArg (fun m : CommRingCat.of L ⟶ Γ(Y, ⊤) => m a) (T.inl_isoIsPushout_hom _ _ P)
  have hB : Function.Bijective (algebraMap L (L ⊗[K] Γ(X, ⊤))) :=
    (e.bijective.of_comp_iff' _).mp (by rw [hc]; exact hp)
  exact Module.FaithfullyFlat.bijective_of_tensorProduct hB

end WP.AlgebraicGeometry.CurveGenus
