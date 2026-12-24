import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedAffineSectionNeighbourhood

/-! Both legs of the actual marked étale scheme chart restricted to an affine source and base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry

/-- The two étale legs and both actual markings remain unchanged after the
pointed affine restriction of their common scheme chart and the resulting
base change of the two targets. -/
theorem actualMarkedAffineCommonSchemeChart_exists
    {T X M Z : Scheme.{0}} [IsAffine T]
    (f : X ⟶ T) (m : M ⟶ T) (σ : T ⟶ X) (ν : T ⟶ M)
    (b : Z ⟶ T) (τ : T ⟶ Z) (l : Z ⟶ X) (n : Z ⟶ M) [Etale l] [Etale n]
    (hτ : τ ≫ b = 𝟙 T) (hl : l ≫ f = b) (hn : n ≫ m = b)
    (hσ : τ ≫ l = σ) (hν : τ ≫ n = ν)
    (W : Z.affineOpens) (t : T) (ht : τ t ∈ W.val) :
    ∃ (B C : CommRingCat) (v : Spec B ⟶ T) (a : Spec C ⟶ Z)
      (p : Spec C ⟶ Spec B) (s : Spec B ⟶ Spec C) (t' : Spec B)
      (l' : Spec C ⟶ pullback f v) (n' : Spec C ⟶ pullback m v),
      IsOpenImmersion v ∧ IsOpenImmersion a ∧ v t' = t ∧
      (∀ z, a z ∈ W.val) ∧ a ≫ b = p ≫ v ∧ s ≫ p = 𝟙 _ ∧ s ≫ a = v ≫ τ ∧
      Etale l' ∧ Etale n' ∧
      l' ≫ pullback.snd f v = p ∧ n' ≫ pullback.snd m v = p ∧
      l' ≫ pullback.fst f v = a ≫ l ∧ n' ≫ pullback.fst m v = a ≫ n ∧
      (s ≫ l') ≫ pullback.fst f v = v ≫ σ ∧ (s ≫ n') ≫ pullback.fst m v = v ≫ ν := by
  obtain ⟨B, C, v, a, p, s, t', hv, ha, ht', hW, hb, hs, hs'⟩ :=
    actualMarkedAffineSectionNeighbourhood_exists b τ hτ W t ht
  let : IsOpenImmersion v := hv
  let : IsOpenImmersion a := ha
  have hL : (a ≫ l) ≫ f = p ≫ v := by rw [Category.assoc, hl, hb]
  have hR : (a ≫ n) ≫ m = p ≫ v := by rw [Category.assoc, hn, hb]
  let l' := pullback.lift (a ≫ l) p hL
  let n' := pullback.lift (a ≫ n) p hR
  have hl' : l' ≫ pullback.fst f v = a ≫ l := pullback.lift_fst _ _ _
  have hn' : n' ≫ pullback.fst m v = a ≫ n := pullback.lift_fst _ _ _
  let : Etale (l' ≫ pullback.fst f v) := hl'.symm ▸ (inferInstance : Etale (a ≫ l))
  let : Etale (n' ≫ pullback.fst m v) := hn'.symm ▸ (inferInstance : Etale (a ≫ n))
  refine ⟨B, C, v, a, p, s, t', l', n', hv, ha, ht', hW, hb, hs, hs',
    Etale.of_comp l' (pullback.fst f v), Etale.of_comp n' (pullback.fst m v),
    pullback.lift_snd _ _ _, pullback.lift_snd _ _ _, hl', hn', ?_, ?_⟩
  · rw [Category.assoc, hl', ← Category.assoc, hs', Category.assoc, hσ]
  · rw [Category.assoc, hn', ← Category.assoc, hs', Category.assoc, hν]

end WP.AlgebraicGeometry
