import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteConductorTopologicalPushout
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-! The actual topological conductor pushout and the exact section
pullback together give the original scheme pushout. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

variable {W N D X : Scheme.{0}} (a : W ⟶ N) (b : W ⟶ D) (f : N ⟶ X) (g : D ⟶ X)
  (h : a ≫ f = b ≫ g)

private abbrev branchRestriction (U : X.Opens) :=
  a.appLE (f ⁻¹ᵁ U) ((a ≫ f) ⁻¹ᵁ U) le_rfl

private abbrev originRestriction (U : X.Opens) :=
  b.appLE (g ⁻¹ᵁ U) ((a ≫ f) ⁻¹ᵁ U) (by rw [h]; exact le_rfl)

/-- The exact canonical section pullback condition on the genuine
scheme conductor square. -/
def ActualConductorSectionPullback : Prop :=
  ∀ U : X.Opens, IsPullback (f.app U) (g.app U)
    (branchRestriction a f U) (originRestriction a b f g h U)

private def onSections {A Y : Scheme.{0}} (i : A ⟶ X) (p : A ⟶ Y)
    (d : X.carrier ⟶ Y.carrier) (hd : i.base ≫ d = p.base) (U : Y.Opens) :
    Γ(Y, U) ⟶ Γ(A, i ⁻¹ᵁ (Opens.map d).obj U) :=
  p.appLE U _ (by
    change (Opens.map (i.base ≫ d)).obj U ≤ (Opens.map p.base).obj U
    rw [hd])

private theorem sameAppLE {A B : Scheme.{0}} {u v : A ⟶ B} (hv : u = v)
    (U : B.Opens) (V : A.Opens) (eu : V ≤ u ⁻¹ᵁ U) (ev : V ≤ v ⁻¹ᵁ U) :
    u.appLE U V eu = v.appLE U V ev := by
  subst v
  rfl

variable {Y : Scheme.{0}} (p : N ⟶ Y) (q : D ⟶ Y) (hpq : a ≫ p = b ≫ q)
  (d : X.carrier ⟶ Y.carrier) (hp : f.base ≫ d = p.base) (hq : g.base ≫ d = q.base)

include hpq in
private theorem onSections_compat (U : Y.Opens) :
    onSections f p d hp U ≫ branchRestriction a f ((Opens.map d).obj U) =
      onSections g q d hq U ≫ originRestriction a b f g h ((Opens.map d).obj U) := by
  unfold onSections branchRestriction originRestriction
  rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
  exact sameAppLE hpq _ _ _ _

variable (hS : ActualConductorSectionPullback a b f g h)

private def sectionDesc (U : Y.Opens) : Γ(Y, U) ⟶ Γ(X, (Opens.map d).obj U) :=
  (hS ((Opens.map d).obj U)).lift
    (onSections f p d hp U) (onSections g q d hq U)
    (onSections_compat a b f g h p q hpq d hp hq U)

@[reassoc] private theorem sectionDesc_fst (U : Y.Opens) :
    sectionDesc a b f g h p q hpq d hp hq hS U ≫ f.app ((Opens.map d).obj U) =
      onSections f p d hp U := (hS _).lift_fst _ _ _

@[reassoc] private theorem sectionDesc_snd (U : Y.Opens) :
    sectionDesc a b f g h p q hpq d hp hq hS U ≫ g.app ((Opens.map d).obj U) =
      onSections g q d hq U := (hS _).lift_snd _ _ _

private def sectionHom :
    Y.presheaf ⟶ (TopCat.Presheaf.pushforward CommRingCat d).obj X.presheaf where
  app U := sectionDesc a b f g h p q hpq d hp hq hS U.unop
  naturality U V t := by
    change Y.presheaf.map t ≫ sectionDesc a b f g h p q hpq d hp hq hS V.unop =
      sectionDesc a b f g h p q hpq d hp hq hS U.unop ≫ X.presheaf.map ((Opens.map d).op.map t)
    apply (hS ((Opens.map d).obj V.unop)).hom_ext
    · rw [Category.assoc, sectionDesc_fst, Category.assoc, f.naturality, sectionDesc_fst_assoc]
      unfold onSections
      rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
    · rw [Category.assoc, sectionDesc_snd, Category.assoc, g.naturality, sectionDesc_snd_assoc]
      unfold onSections
      rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]

include hpq hp hq hS in
private theorem exists_presheafedSpaceHom :
    ∃ u : X.toPresheafedSpace ⟶ Y.toPresheafedSpace, u.base = d ∧
      f.toPshHom ≫ u = p.toPshHom ∧ g.toPshHom ≫ u = q.toPshHom := by
  let u : X.toPresheafedSpace ⟶ Y.toPresheafedSpace :=
    ⟨d, sectionHom a b f g h p q hpq d hp hq hS⟩
  refine ⟨u, rfl, ?_, ?_⟩
  · apply PresheafedSpace.ext _ _ hp
    apply NatTrans.ext
    funext U
    change (sectionDesc a b f g h p q hpq d hp hq hS U.unop ≫ f.app ((Opens.map d).obj U.unop)) ≫
      _ = p.app U.unop
    rw [sectionDesc_fst]
    unfold onSections
    simp only [Functor.whiskerRight_app, eqToHom_app]
    rw [Scheme.Hom.appLE_map]
    exact p.appLE_eq_app
  · apply PresheafedSpace.ext _ _ hq
    apply NatTrans.ext
    funext U
    change (sectionDesc a b f g h p q hpq d hp hq hS U.unop ≫ g.app ((Opens.map d).obj U.unop)) ≫
      _ = q.app U.unop
    rw [sectionDesc_snd]
    unfold onSections
    simp only [Functor.whiskerRight_app, eqToHom_app]
    rw [Scheme.Hom.appLE_map]
    exact q.appLE_eq_app

include hS in
private theorem presheafedSpaceHom_ext
    (u v : X.toPresheafedSpace ⟶ Y.toPresheafedSpace) (hbase : u.base = v.base)
    (hf : f.toPshHom ≫ u = f.toPshHom ≫ v)
    (hg : g.toPshHom ≫ u = g.toPshHom ≫ v) : u = v := by
  rcases u with ⟨k, u⟩
  rcases v with ⟨l, v⟩
  dsimp only at hbase
  subst l
  congr 1
  apply NatTrans.ext
  funext U
  apply (hS ((Opens.map k).obj U.unop)).hom_ext
  · have hu := PresheafedSpace.congr_app hf U
    simp only [PresheafedSpace.comp_c_app, eqToHom_refl, N.presheaf.map_id] at hu
    exact hu.trans (Category.comp_id _)
  · have hu := PresheafedSpace.congr_app hg U
    simp only [PresheafedSpace.comp_c_app, eqToHom_refl, D.presheaf.map_id] at hu
    exact hu.trans (Category.comp_id _)

private theorem schemeHom_eq_of_toPshHom {A B : Scheme.{0}} {v w : A ⟶ B}
    (h : v.toPshHom = w.toPshHom) : v = w :=
  Scheme.Hom.ext' (LocallyRingedSpace.Hom.ext' h)

private theorem localStalk_of_surjectiveProjection {A B T : Scheme.{0}}
    (f : A ⟶ B) (p : A ⟶ T)
    (u : B.toPresheafedSpace ⟶ T.toPresheafedSpace) (hu : f.toPshHom ≫ u = p.toPshHom)
    (x : A) : IsLocalHom (u.stalkMap (f x)).hom := by
  let e : T.presheaf.stalk (u.base (f x)) ⟶ T.presheaf.stalk (p x) :=
    eqToHom (congrArg (fun v : A.toPresheafedSpace ⟶ T.toPresheafedSpace ↦
      T.presheaf.stalk (v.base x)) hu)
  have he : u.stalkMap (f x) ≫ f.stalkMap x = e ≫ p.stalkMap x :=
    (PresheafedSpace.stalkMap.comp f.toPshHom u x).symm.trans
      (PresheafedSpace.stalkMap.congr_hom _ _ hu x)
  have h : IsLocalHom ((u.stalkMap (f x) ≫ f.stalkMap x).hom) := by
    rw [he]
    let _ : IsIso e := inferInstanceAs (IsIso (eqToHom _))
    let _ : IsLocalHom e.hom := isLocalHom_of_isIso e
    change IsLocalHom ((p.stalkMap x).hom.comp e.hom)
    exact RingHom.isLocalHom_comp _ _
  exact isLocalHom_of_comp (u.stalkMap (f x)).hom (f.stalkMap x).hom

set_option maxHeartbeats 1500000 in
-- The sectionwise and topological identifications keep the exact original maps.
/-- A true Cartesian conductor square whose normalized projection is
closed surjective and injective off the conductor is the original
scheme pushout as soon as its exact structure section square is a
pullback. -/
theorem actualFiniteConductor_schemeIsPushout_of_sections
    {W N D X : Scheme.{0}} (a : W ⟶ N) (b : W ⟶ D) (f : N ⟶ X) (g : D ⟶ X)
    [Surjective f] [UniversallyClosed f] (H : IsPullback a b f g)
    (hInjective : Set.InjOn f (f ⁻¹' (Set.range g)ᶜ))
    (hS : ActualConductorSectionPullback a b f g H.w) : IsPushout a b f g := by
  let hTop := actualFiniteConductor_topologicalIsPushout a b f g H hInjective
  have hLift (Q : PushoutCocone a b) : ∃ u : X ⟶ Q.pt, f ≫ u = Q.inl ∧ g ≫ u = Q.inr := by
    have hBase : a.base ≫ Q.inl.base = b.base ≫ Q.inr.base :=
      congrArg (fun m : W ⟶ Q.pt ↦ m.base) Q.condition
    let d := hTop.desc Q.inl.base Q.inr.base hBase
    obtain ⟨u, _, hf, hg⟩ := exists_presheafedSpaceHom a b f g H.w Q.inl Q.inr Q.condition d
      (hTop.inl_desc _ _ _) (hTop.inr_desc _ _ _) hS
    have hLocal (x : X) : IsLocalHom (u.stalkMap x).hom := by
      obtain ⟨y, rfl⟩ := f.surjective x
      exact localStalk_of_surjectiveProjection f Q.inl u hf y
    let v : X ⟶ Q.pt := ⟨LocallyRingedSpace.homMk ⟨u⟩ hLocal⟩
    exact ⟨v, schemeHom_eq_of_toPshHom hf, schemeHom_eq_of_toPshHom hg⟩
  let lift (Q : PushoutCocone a b) := (hLift Q).choose
  have lift_f (Q) : f ≫ lift Q = Q.inl := (hLift Q).choose_spec.1
  have lift_g (Q) : g ≫ lift Q = Q.inr := (hLift Q).choose_spec.2
  refine IsPushout.of_isColimit' ⟨H.w⟩
    (PushoutCocone.IsColimit.mk _ lift lift_f lift_g ?_)
  intro Q m hm hn
  have hf : f ≫ m = f ≫ lift Q := hm.trans (lift_f Q).symm
  have hg : g ≫ m = g ≫ lift Q := hn.trans (lift_g Q).symm
  have ht : m.base = (lift Q).base := hTop.hom_ext
    (congrArg (fun v : N ⟶ Q.pt ↦ v.base) hf)
    (congrArg (fun v : D ⟶ Q.pt ↦ v.base) hg)
  exact schemeHom_eq_of_toPshHom (presheafedSpaceHom_ext a b f g H.w hS _ _ ht
    (congrArg (fun v : N ⟶ Q.pt ↦ v.toPshHom) hf)
    (congrArg (fun v : D ⟶ Q.pt ↦ v.toPshHom) hg))

end WP.AlgebraicGeometry.MarkedCurves
