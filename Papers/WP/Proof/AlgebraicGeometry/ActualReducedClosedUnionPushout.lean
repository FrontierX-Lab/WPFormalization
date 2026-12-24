import Papers.WP.Proof.AlgebraicGeometry.ActualReducedClosedUnionPresheafMorphism

/-! A reduced scheme covered by two actual closed subschemes is their
scheme pushout over the closed subscheme defined by the sum of their ideals. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Scheme.IdealSheafData

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem schemeHom_ext_of_toPshHom {X Y : Scheme.{0}} {u v : X ⟶ Y}
    (h : u.toPshHom = v.toPshHom) : u = v :=
  Scheme.Hom.ext' (LocallyRingedSpace.Hom.ext' h)

private theorem localStalk_of_closedPart {A X Y : Scheme.{0}} (i : A ⟶ X) (a : A ⟶ Y)
    (g : X.toPresheafedSpace ⟶ Y.toPresheafedSpace) (hg : i.toPshHom ≫ g = a.toPshHom)
    (x : A) : IsLocalHom (g.stalkMap (i x)).hom := by
  let e : Y.presheaf.stalk (g.base (i x)) ⟶ Y.presheaf.stalk (a x) :=
    eqToHom (congrArg (fun u : A.toPresheafedSpace ⟶ Y.toPresheafedSpace =>
      Y.presheaf.stalk (u.base x)) hg)
  have he : g.stalkMap (i x) ≫ i.stalkMap x = e ≫ a.stalkMap x :=
    (PresheafedSpace.stalkMap.comp i.toPshHom g x).symm.trans
      (PresheafedSpace.stalkMap.congr_hom _ _ hg x)
  have h : IsLocalHom ((g.stalkMap (i x) ≫ i.stalkMap x).hom) := by
    rw [he]
    let : IsIso e := inferInstanceAs (IsIso (eqToHom _))
    let : IsLocalHom e.hom := isLocalHom_of_isIso e
    change IsLocalHom ((a.stalkMap x).hom.comp e.hom)
    exact RingHom.isLocalHom_comp _ _
  exact isLocalHom_of_comp (g.stalkMap (i x)).hom (i.stalkMap x).hom

variable {X : Scheme.{0}} (I J : X.IdealSheafData)

private abbrev leftPart := inclusion (le_sup_left : I ≤ I ⊔ J)
private abbrev rightPart := inclusion (le_sup_right : J ≤ I ⊔ J)

private theorem closedUnion_pushout_lift (hIJ : I ⊓ J = ⊥)
    (cover : Set.range I.subschemeι ∪ Set.range J.subschemeι = Set.univ)
    (Q : PushoutCocone (leftPart I J) (rightPart I J)) :
    ∃ g : X ⟶ Q.pt, I.subschemeι ≫ g = Q.inl ∧ J.subschemeι ≫ g = Q.inr := by
  let H := closedUnion_subscheme_topological_isPushout I J cover
  have hbase : (leftPart I J).base ≫ Q.inl.base = (rightPart I J).base ≫ Q.inr.base :=
    congrArg (fun m : (I ⊔ J).subscheme ⟶ Q.pt => m.base) Q.condition
  let d := H.desc Q.inl.base Q.inr.base hbase
  obtain ⟨g, _, ha, hb⟩ := closedUnion_exists_presheafedSpaceHom I J Q.inl Q.inr Q.condition d
    (H.inl_desc _ _ _) (H.inr_desc _ _ _) hIJ
  have hg (x : X) : IsLocalHom (g.stalkMap x).hom := by
    have hx : x ∈ Set.range I.subschemeι ∪ Set.range J.subschemeι := cover.symm ▸ Set.mem_univ x
    rcases hx with ⟨u, rfl⟩ | ⟨v, rfl⟩
    · exact localStalk_of_closedPart I.subschemeι Q.inl g ha u
    · exact localStalk_of_closedPart J.subschemeι Q.inr g hb v
  let a : X ⟶ Q.pt := ⟨LocallyRingedSpace.homMk ⟨g⟩ hg⟩
  exact ⟨a, schemeHom_ext_of_toPshHom ha, schemeHom_ext_of_toPshHom hb⟩

/-- A scheme covered by two actual closed parts with zero intersection
of defining ideals is a pushout of schemes through their schematic intersection. -/
theorem closedUnion_subscheme_isPushout (hIJ : I ⊓ J = ⊥)
    (cover : Set.range I.subschemeι ∪ Set.range J.subschemeι = Set.univ) :
    IsPushout (leftPart I J) (rightPart I J) I.subschemeι J.subschemeι := by
  let H := closedUnion_subscheme_topological_isPushout I J cover
  let lift (Q : PushoutCocone (leftPart I J) (rightPart I J)) :=
    (closedUnion_pushout_lift I J hIJ cover Q).choose
  have hLift (Q : PushoutCocone (leftPart I J) (rightPart I J)) :
      I.subschemeι ≫ lift Q = Q.inl ∧ J.subschemeι ≫ lift Q = Q.inr :=
    (closedUnion_pushout_lift I J hIJ cover Q).choose_spec
  refine IsPushout.of_isColimit' ⟨(inclusion_subschemeι le_sup_left).trans
    (inclusion_subschemeι le_sup_right).symm⟩
    (PushoutCocone.IsColimit.mk _ lift (fun Q => (hLift Q).1) (fun Q => (hLift Q).2) ?_)
  intro Q m hm hn
  have hI : I.subschemeι ≫ m = I.subschemeι ≫ lift Q := hm.trans (hLift Q).1.symm
  have hJ : J.subschemeι ≫ m = J.subschemeι ≫ lift Q := hn.trans (hLift Q).2.symm
  have hBase : m.base = (lift Q).base := H.hom_ext
    (congrArg (fun t : I.subscheme ⟶ Q.pt => t.base) hI)
    (congrArg (fun t : J.subscheme ⟶ Q.pt => t.base) hJ)
  exact schemeHom_ext_of_toPshHom (closedUnion_presheafedSpaceHom_ext I J hIJ _ _ hBase
    (congrArg (fun t : I.subscheme ⟶ Q.pt => t.toPshHom) hI)
    (congrArg (fun t : J.subscheme ⟶ Q.pt => t.toPshHom) hJ))

/-- A reduced scheme covered by two actual closed subschemes is the
scheme pushout over the closed subscheme defined by their sum. -/
theorem reducedClosedUnion_subscheme_isPushout [IsReduced X]
    (cover : Set.range I.subschemeι ∪ Set.range J.subschemeι = Set.univ) :
    IsPushout (leftPart I J) (rightPart I J) I.subschemeι J.subschemeι := by
  have hKer := closedUnion_ker_inf_eq_bot I.subschemeι J.subschemeι cover
  rw [ker_subschemeι, ker_subschemeι] at hKer
  exact closedUnion_subscheme_isPushout I J hKer cover

/-- The actual closed subscheme defined by the sum of the ideal sheaves is
the scheme-theoretic intersection of the two closed parts. -/
theorem closedUnion_subschemeIntersection_isPullback :
    IsPullback (leftPart I J) (rightPart I J) I.subschemeι J.subschemeι := by
  let lift (Q : PullbackCone I.subschemeι J.subschemeι) : Q.pt ⟶ (I ⊔ J).subscheme :=
    IsClosedImmersion.lift (I ⊔ J).subschemeι (Q.fst ≫ I.subschemeι) (by
      rw [ker_subschemeι]
      apply sup_le
      · simpa only [ker_subschemeι] using Q.fst.le_ker_comp I.subschemeι
      · rw [Q.condition]
        simpa only [ker_subschemeι] using Q.snd.le_ker_comp J.subschemeι)
  have hLift (Q : PullbackCone I.subschemeι J.subschemeι) :
      lift Q ≫ (I ⊔ J).subschemeι = Q.fst ≫ I.subschemeι := IsClosedImmersion.lift_fac _ _ _
  refine IsPullback.of_isLimit' ⟨(inclusion_subschemeι le_sup_left).trans
    (inclusion_subschemeι le_sup_right).symm⟩ (PullbackCone.IsLimit.mk _ lift ?_ ?_ ?_)
  · intro Q
    apply (cancel_mono I.subschemeι).mp
    rw [Category.assoc, inclusion_subschemeι, hLift]
  · intro Q
    apply (cancel_mono J.subschemeι).mp
    rw [Category.assoc, inclusion_subschemeι, hLift, Q.condition]
  · intro Q m hm _
    apply (cancel_mono (I ⊔ J).subschemeι).mp
    rw [hLift, ← inclusion_subschemeι (le_sup_left : I ≤ I ⊔ J), ← Category.assoc, hm]

/-- Two actual closed immersions covering a reduced scheme exhibit it as
the scheme pushout of those closed parts over their actual pullback. -/
theorem reducedClosedUnion_isPushout {A B X : Scheme.{0}} [IsReduced X]
    (i : A ⟶ X) (j : B ⟶ X) [IsClosedImmersion i] [IsClosedImmersion j]
    (cover : Set.range i ∪ Set.range j = Set.univ) :
    IsPushout (pullback.fst i j) (pullback.snd i j) i j := by
  let I := i.ker
  let J := j.ker
  let a : A ≅ I.subscheme := asIso i.toImage
  let b : B ≅ J.subscheme := asIso j.toImage
  have hi : a.hom ≫ I.subschemeι = i := i.toImage_imageι
  have hj : b.hom ≫ J.subschemeι = j := j.toImage_imageι
  have hi' : a.inv ≫ i = I.subschemeι := by rw [← hi, a.inv_hom_id_assoc]
  have hj' : b.inv ≫ j = J.subschemeι := by rw [← hj, b.inv_hom_id_assoc]
  have rangeEq {C : Scheme.{0}} {L : X.IdealSheafData} (m : C ⟶ X)
      (e : C ≅ L.subscheme) (hm : e.hom ≫ L.subschemeι = m) :
      Set.range L.subschemeι = Set.range m := by
    rw [← hm]
    exact (e.hom.homeomorph.surjective.range_comp _).symm
  let P := reducedClosedUnion_subscheme_isPushout I J (by
    rw [rangeEq i a hi, rangeEq j b hj]
    exact cover)
  have hPB : IsPullback (leftPart I J ≫ a.inv) (rightPart I J ≫ b.inv) i j :=
    (closedUnion_subschemeIntersection_isPullback I J).of_iso (Iso.refl _) a.symm b.symm
      (Iso.refl _) (by simp) (by simp) (by simpa using hi'.symm) (by simpa using hj'.symm)
  exact P.of_iso hPB.isoPullback a.symm b.symm (Iso.refl _)
    hPB.isoPullback_hom_fst.symm hPB.isoPullback_hom_snd.symm
    (by simpa using hi'.symm) (by simpa using hj'.symm)

end WP.AlgebraicGeometry.MarkedCurves
