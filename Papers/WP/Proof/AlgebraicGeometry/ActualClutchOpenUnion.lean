import Papers.WP.Proof.AlgebraicGeometry.ActualReducedClosedUnionPushout

/-! Restricting two closed parts of a reduced scheme to a common open. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch

variable {X Y Z W U : Scheme.{0}} {a : W ⟶ X} {b : W ⟶ Y}
    {i : X ⟶ Z} {j : Y ⟶ Z}

theorem trace_square (h : IsPullback a b i j) (u : U ⟶ Z) [Mono u]
    {a' : W ⟶ pullback i u} {b' : W ⟶ pullback j u}
    (ha : a' ≫ pullback.fst i u = a) (hb : b' ≫ pullback.fst j u = b) :
    IsPullback a' b' (pullback.snd i u) (pullback.snd j u) := by
  apply IsPullback.mk'
  · apply (cancel_mono u).mp
    rw [Category.assoc, Category.assoc, ← pullback.condition, ← pullback.condition,
      ← Category.assoc, ← Category.assoc, ha, hb, h.w]
  · intro T f g hf hg
    exact h.hom_ext (by rw [← ha, ← Category.assoc, hf, Category.assoc])
      (by rw [← hb, ← Category.assoc, hg, Category.assoc])
  intro T f g he
  have h' : (f ≫ pullback.fst i u) ≫ i = (g ≫ pullback.fst j u) ≫ j := by
    rw [Category.assoc, Category.assoc, pullback.condition, pullback.condition,
      ← Category.assoc, ← Category.assoc, he]
  refine ⟨h.lift _ _ h', ?_, ?_⟩
  · apply (cancel_mono (pullback.fst i u)).mp
    rw [Category.assoc, ha, h.lift_fst]
  apply (cancel_mono (pullback.fst j u)).mp
  rw [Category.assoc, hb, h.lift_snd]

theorem trace_cover (h : Set.range i ∪ Set.range j = Set.univ) (u : U ⟶ Z) :
    Set.range (pullback.snd i u) ∪ Set.range (pullback.snd j u) = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  have ht : u x ∈ Set.range i ∪ Set.range j := by rw [h]; trivial
  rcases ht with ⟨y, hy⟩ | ⟨y, hy⟩
  · obtain ⟨z, _, hz⟩ := Scheme.exists_preimage_of_isPullback (IsPullback.of_hasPullback i u)
      y x hy
    exact Or.inl ⟨z, hz⟩
  obtain ⟨z, _, hz⟩ := Scheme.exists_preimage_of_isPullback (IsPullback.of_hasPullback j u)
    y x hy
  exact Or.inr ⟨z, hz⟩

theorem trace_pushout [IsClosedImmersion i] [IsClosedImmersion j] [IsReduced U]
    (h : IsPullback a b i j) (hc : Set.range i ∪ Set.range j = Set.univ)
    (u : U ⟶ Z) [Mono u] {a' : W ⟶ pullback i u} {b' : W ⟶ pullback j u}
    (ha : a' ≫ pullback.fst i u = a) (hb : b' ≫ pullback.fst j u = b) :
    IsPushout a' b' (pullback.snd i u) (pullback.snd j u) := by
  have hs := trace_square h u ha hb
  exact (reducedClosedUnion_isPushout _ _ (trace_cover hc u)).of_iso
    hs.isoPullback.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp) (by simp) (by simp) (by simp)

end WP.AlgebraicGeometry.MarkedCurves.Clutch
