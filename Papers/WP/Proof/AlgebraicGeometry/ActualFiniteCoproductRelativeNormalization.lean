import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteSchemeCoproductMap
import Mathlib.AlgebraicGeometry.Normalization

/-! The relative normalization in a finite disjoint union of sources
is the genuine finite disjoint union of the relative normalizations. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X : Scheme.{0}} {n : ℕ} (D : Fin (n + 1) → Scheme.{0}) (f : ∀ i, D i ⟶ X)
  [∀ i, QuasiCompact (f i)] [∀ i, QuasiSeparated (f i)]
  [QuasiCompact (Sigma.desc f)] [QuasiSeparated (Sigma.desc f)]

private abbrev parts := fun i ↦ (f i).normalization
private abbrev g : (∐ parts D f) ⟶ X := Sigma.desc fun i ↦ (f i).fromNormalization
private abbrev t : (∐ D) ⟶ ∐ parts D f :=
  Sigma.desc fun i ↦ (f i).toNormalization ≫ Sigma.ι (parts D f) i

omit [QuasiCompact (Sigma.desc f)] [QuasiSeparated (Sigma.desc f)] in
private theorem parts_comp : Sigma.desc f = t D f ≫ g D f := by
  apply Sigma.hom_ext
  intro i
  simp [t, g]

variable (hFin : ∀ i, IsFinite (f i).fromNormalization)

private def toParts : (Sigma.desc f).normalization ⟶ ∐ parts D f := by
  let _ : IsFinite (g D f) := actualFiniteSchemeCoproductMap_isFinite n (parts D f) _ hFin
  exact (Sigma.desc f).normalizationDesc (t D f) (g D f) (parts_comp D f)

private def fromParts : (∐ parts D f) ⟶ (Sigma.desc f).normalization :=
  Sigma.desc fun i ↦ (f i).normalizationDesc
    (Sigma.ι D i ≫ (Sigma.desc f).toNormalization) (Sigma.desc f).fromNormalization
    (by simp)

private theorem fromParts_over :
    fromParts D f ≫ (Sigma.desc f).fromNormalization = g D f := by
  apply Sigma.hom_ext
  intro i
  simp [fromParts, g]

private theorem fromParts_fromGeneric :
    t D f ≫ fromParts D f = (Sigma.desc f).toNormalization := by
  apply Sigma.hom_ext
  intro i
  simp [t, fromParts]

set_option maxHeartbeats 1500000 in
-- Both original finite coproduct comparisons are unique over the same target.
/-- Relative normalization in an actual finite coproduct of sources
with finite normalizations agrees with the finite coproduct of their
actual normalizations over the original target. -/
def actualFiniteCoproductRelativeNormalizationIso :
    (Sigma.desc f).normalization ≅ ∐ parts D f where
  hom := toParts D f hFin
  inv := fromParts D f
  hom_inv_id := by
    let H := Sigma.desc f
    let a := toParts D f hFin
    let b := fromParts D f
    let _ : IsFinite (g D f) := actualFiniteSchemeCoproductMap_isFinite n (parts D f) _ hFin
    apply Scheme.Hom.normalization.hom_ext H _ _ H.fromNormalization
    · change H.toNormalization ≫ a ≫ b = H.toNormalization ≫ 𝟙 _
      rw [← Category.assoc]
      have h : H.toNormalization ≫ a = t D f :=
        H.toNormalization_normalizationDesc _ _ (parts_comp D f)
      rw [h, fromParts_fromGeneric, Category.comp_id]
    · change (a ≫ b) ≫ H.fromNormalization = _
      rw [Category.assoc, fromParts_over]
      exact H.normalizationDesc_comp _ _ (parts_comp D f)
    · exact Category.id_comp _
  inv_hom_id := by
    let H := Sigma.desc f
    let a := toParts D f hFin
    let b := fromParts D f
    let _ : IsFinite (g D f) := actualFiniteSchemeCoproductMap_isFinite n (parts D f) _ hFin
    have hA : a ≫ g D f = H.fromNormalization := H.normalizationDesc_comp _ _ (parts_comp D f)
    have ht : H.toNormalization ≫ a = t D f :=
      H.toNormalization_normalizationDesc _ _ (parts_comp D f)
    change b ≫ a = 𝟙 _
    apply Sigma.hom_ext
    intro i
    apply Scheme.Hom.normalization.hom_ext (f i) _ _ (g D f)
    · change (f i).toNormalization ≫ Sigma.ι (parts D f) i ≫ b ≫ a =
        (f i).toNormalization ≫ Sigma.ι (parts D f) i ≫ 𝟙 _
      simp only [Category.comp_id]
      have hbi : (f i).toNormalization ≫ Sigma.ι (parts D f) i ≫ b =
          Sigma.ι D i ≫ H.toNormalization := by simp [b, fromParts, H]
      calc
        _ = ((f i).toNormalization ≫ Sigma.ι (parts D f) i ≫ b) ≫ a := by
          simp only [Category.assoc]
        _ = (Sigma.ι D i ≫ H.toNormalization) ≫ a := congrArg (· ≫ a) hbi
        _ = Sigma.ι D i ≫ t D f := by rw [Category.assoc, ht]
        _ = _ := by simp [t]
    · change (Sigma.ι (parts D f) i ≫ b ≫ a) ≫ g D f = _
      rw [Category.assoc, Category.assoc, hA, fromParts_over]
      simp [g]
    · simp [g]

/-- The coproduct normalization comparison fixes the actual original
structure morphism over the shared target. -/
theorem actualFiniteCoproductRelativeNormalizationIso_over :
    (actualFiniteCoproductRelativeNormalizationIso D f hFin).hom ≫
      Sigma.desc (fun i ↦ (f i).fromNormalization) = (Sigma.desc f).fromNormalization := by
  let _ : IsFinite (g D f) := actualFiniteSchemeCoproductMap_isFinite n (parts D f) _ hFin
  change toParts D f hFin ≫ g D f = _
  exact (Sigma.desc f).normalizationDesc_comp _ _ (parts_comp D f)

end WP.AlgebraicGeometry.MarkedCurves
