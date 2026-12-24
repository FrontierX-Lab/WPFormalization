import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-! Affine restriction of an actual lifted section through a chosen affine open of its étale chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry

/-- After restricting the actual affine base near the marked point, an affine
open of the actual chart contains the whole lifted section. The chart and the
base restrictions are the literal open immersions. -/
theorem actualMarkedAffineSectionNeighbourhood_exists
    {T Z : Scheme.{0}} [IsAffine T] (b : Z ⟶ T) (τ : T ⟶ Z) (hτ : τ ≫ b = 𝟙 T)
    (W : Z.affineOpens) (t : T) (ht : τ t ∈ W.val) :
    ∃ (B C : CommRingCat) (v : Spec B ⟶ T) (a : Spec C ⟶ Z)
      (p : Spec C ⟶ Spec B) (s : Spec B ⟶ Spec C) (t' : Spec B),
      IsOpenImmersion v ∧ IsOpenImmersion a ∧ v t' = t ∧
      (∀ z, a z ∈ W.val) ∧ a ≫ b = p ≫ v ∧ s ≫ p = 𝟙 _ ∧ s ≫ a = v ≫ τ := by
  let O := τ ⁻¹ᵁ W.val
  obtain ⟨V, hV, htV, hVO⟩ := exists_isAffineOpen_mem_and_subset (U := O) ht
  let B := Γ(T, V)
  let v := hV.fromSpec
  let t' := hV.isoSpec.hom ⟨t, htV⟩
  let V' := Spec B
  let bW := W.val.ι ≫ b
  have hSub : Set.range (v ≫ τ) ⊆ Set.range W.val.ι := by
    rintro _ ⟨x, rfl⟩
    have hx : v x ∈ V := by
      change v x ∈ (V : Set T)
      rw [← hV.range_fromSpec]
      exact ⟨x, rfl⟩
    have hx' : τ (v x) ∈ W.val := hVO hx
    exact ⟨⟨τ (v x), hx'⟩, rfl⟩
  let d := IsOpenImmersion.lift W.val.ι (v ≫ τ) hSub
  have hd : d ≫ W.val.ι = v ≫ τ := IsOpenImmersion.lift_fac _ _ _
  have hd' : d ≫ bW = v := by
    rw [← Category.assoc, hd, Category.assoc, hτ, Category.comp_id]
  let G := pullback bW v
  let : IsAffine W.val.toScheme := W.property
  let : IsAffine G := inferInstanceAs (IsAffine (pullback bW v))
  let C := Γ(G, ⊤)
  let e := G.isoSpec
  let a := e.inv ≫ pullback.fst bW v ≫ W.val.ι
  let p := e.inv ≫ pullback.snd bW v
  let l := pullback.lift d (𝟙 V') (hd'.trans (Category.id_comp _).symm)
  let s := l ≫ e.hom
  have ht' : v t' = t := by
    change v (hV.isoSpec.hom ⟨t, htV⟩) = _
    rw [← Scheme.Hom.comp_apply, hV.isoSpec_hom_fromSpec]
    rfl
  have ha : IsOpenImmersion a := inferInstanceAs (IsOpenImmersion (e.inv ≫ pullback.fst bW v ≫ W.val.ι))
  refine ⟨B, C, v, a, p, s, t', inferInstance, ha, ht', ?_, ?_, ?_, ?_⟩
  · intro z
    exact ((pullback.fst bW v) (e.inv z)).property
  · simp only [a, p, Category.assoc]
    rw [show pullback.fst bW v ≫ W.val.ι ≫ b = pullback.snd bW v ≫ v from pullback.condition]
  · simp only [s, p, Category.assoc, Iso.hom_inv_id_assoc, l, pullback.lift_snd]
    rfl
  · simp only [s, a, Category.assoc, Iso.hom_inv_id_assoc, l, pullback.lift_fst_assoc, hd]

end WP.AlgebraicGeometry
