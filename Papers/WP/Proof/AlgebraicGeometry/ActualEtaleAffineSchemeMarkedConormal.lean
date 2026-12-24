import Papers.WP.Proof.AlgebraicGeometry.ActualAffineEtaleWholeMarkCotangent

/-! The actual affine scheme chart supplies the canonical étale conormal map. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open AlgebraicGeometry CategoryTheory
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem conormalMap_isIso_congr {R A B : Scheme.{0}}
    {s s' : R ⟶ A} {t t' : R ⟶ B} {f f' : B ⟶ A}
    (hs : s = s') (ht : t = t') (hf : f = f') (h : t ≫ f = 𝟙 R ≫ s)
    (h' : t' ≫ f' = 𝟙 R ≫ s') :
    IsIso (conormalMap s t f (𝟙 _) h) ↔ IsIso (conormalMap s' t' f' (𝟙 _) h') := by
  subst s'
  subst t'
  subst f'
  rfl

/-- Genuine split affine scheme maps over a common base have an invertible
canonical conormal comparison along their actual étale map. -/
theorem actualEtaleAffineSchemeMarkedConormal_map_isIso {R A B : CommRingCat}
    [IsNoetherianRing B] (p : Spec A ⟶ Spec R) (q : Spec B ⟶ Spec R)
    (s : Spec R ⟶ Spec A) (t : Spec R ⟶ Spec B) (f : Spec B ⟶ Spec A)
    [Etale f] (hp : s ≫ p = 𝟙 _) (hq : t ≫ q = 𝟙 _) (hf : f ≫ p = q) (h : t ≫ f = s) :
    IsIso (conormalMap s t f (𝟙 _) (h.trans (Category.id_comp _).symm)) := by
  let r := Spec.preimage p
  let r' := Spec.preimage q
  let a := Spec.preimage s
  let b := Spec.preimage t
  let j := Spec.preimage f
  have hr : r ≫ a = 𝟙 R := by
    apply Spec.map_injective
    simpa only [r, a, Spec.map_comp, Spec.map_preimage, Spec.map_id] using hp
  have hr' : r' ≫ b = 𝟙 R := by
    apply Spec.map_injective
    simpa only [r', b, Spec.map_comp, Spec.map_preimage, Spec.map_id] using hq
  have hj : r ≫ j = r' := by
    apply Spec.map_injective
    simpa only [r, j, r', Spec.map_comp, Spec.map_preimage] using hf
  have hb : j ≫ b = a := by
    apply Spec.map_injective
    simpa only [j, b, a, Spec.map_comp, Spec.map_preimage] using h
  let : Algebra R A := r.hom.toAlgebra
  let : Algebra R B := r'.hom.toAlgebra
  let ε : A →ₐ[R] R := { __ := a.hom, commutes' := ConcreteCategory.congr_hom hr }
  let η : B →ₐ[R] R := { __ := b.hom, commutes' := ConcreteCategory.congr_hom hr' }
  let φ : A →ₐ[R] B := { __ := j.hom, commutes' := ConcreteCategory.congr_hom hj }
  have hφ : φ.toRingHom.Etale := by
    have hE : Etale (Spec.map j) := (Spec.map_preimage f).symm ▸ inferInstanceAs (Etale f)
    exact (HasRingHomProperty.Spec_iff (P := @Etale)).mp hE
  have hMark : η.comp φ = ε := by
    ext x
    exact ConcreteCategory.congr_hom hb x
  have hIso := actualAffineEtaleWholeMarkCotangent_map_isIso ε η φ hφ hMark
  have hs' : Spec.map (CommRingCat.ofHom ε.toRingHom) = s := Spec.map_preimage _
  have ht' : Spec.map (CommRingCat.ofHom η.toRingHom) = t := Spec.map_preimage _
  have hf' : Spec.map (CommRingCat.ofHom φ.toRingHom) = f := Spec.map_preimage _
  exact (conormalMap_isIso_congr hs' ht' hf' _ _).mp hIso

end WP.AlgebraicGeometry.MarkedCurves
