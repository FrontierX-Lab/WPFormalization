import Papers.WP.Proof.AlgebraicGeometry.ActualPencilOpenParameter

/-! Every complex stable marked curve occurs with its original sections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

variable {S X Y : Scheme.{0}} {p : X ⟶ S} {n : ℕ}

open WP.Geometry.Prestable
variable {g n : ℕ}
local notation "U" => Spec (CommRingCat.of ℂ)



theorem exists_goodFibre (F : StableMarkedCurveFamily U g n) (hr : 2 < 2 * g + n) :
    ∃ (m r : ℕ) (b : U ⟶ (good m r n).toScheme)
      (v : F.prestable.curve ⟶ Good.total m r n),
      b ≫ (good m r n).ι ≫ orderedMap m r n = 𝟙 U ∧
      IsPullback v F.prestable.projection (Good.proj m r n) b ∧
      ∀ i, F.prestable.marks i ≫ v = b ≫ Good.mark m r n i := by
  obtain ⟨m,r,b,v,hb,hv,hm⟩ := exists_orderedFibre F hr
  let D := ordered m r n
  let W := good m r n
  have h : Set.range b ⊆ Set.range W.ι := by
    rintro _ ⟨x,rfl⟩
    have hx : x = IsLocalRing.closedPoint ℂ := Subsingleton.elim _ _
    subst x
    exact ⟨⟨_, in_mark_open (orderedMap m r n) hb hv D.mark D.mark_section
      F.prestable.marks hm F.prestable.disjoint F.prestable.smoothMarks⟩,rfl⟩
  let t := IsOpenImmersion.lift W.ι b h
  have ht : t ≫ W.ι = b := IsOpenImmersion.lift_fac W.ι b h
  let q := F.prestable.projection
  let a : F.prestable.curve ⟶ Good.total m r n :=
    pullback.lift (q ≫ t) v (by rw [Category.assoc, ht, hv.w])
  have ha : a ≫ Good.proj m r n = q ≫ t := pullback.lift_fst _ _ _
  have ha' : a ≫ pullback.snd W.ι D.projection = v := pullback.lift_snd _ _ _
  refine ⟨m,r,t,a,?_,?_,fun i => ?_⟩
  · rw [← Category.assoc, ht]
    exact hb
  · apply IsPullback.of_right _ ha (IsPullback.of_hasPullback W.ι D.projection).flip
    rw [ha', ht]
    exact hv
  · apply pullback.hom_ext
    · change (F.prestable.marks i ≫ a) ≫ Good.proj m r n =
        (t ≫ Good.mark m r n i) ≫ Good.proj m r n
      rw [Category.assoc, Category.assoc, ha, Good.section_eq, ← Category.assoc,
        F.prestable.section_eq, Category.id_comp, Category.comp_id]
    · rw [Category.assoc, ha', hm, Category.assoc, Good.mark, actualScalarSection_snd,
        ← Category.assoc, ht]


end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
