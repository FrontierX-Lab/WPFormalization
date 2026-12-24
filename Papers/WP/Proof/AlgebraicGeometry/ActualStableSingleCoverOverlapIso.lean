import Papers.WP.Proof.AlgebraicGeometry.StableMarkedPseudofunctorDescentProjections
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-! Restrictions of true stable-family descent arrows along two independent base triangles. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Opposite

namespace WP.AlgebraicGeometry.MarkedCurves

variable {g n : ℕ} {S T U V : Scheme.{0}}
  (F : StableMarkedCurveFamily S g n) (G : StableMarkedCurveFamily T g n)
  (i : U ⟶ S) (j : U ⟶ T) (e : cartesianStableFamily F i ⟶ cartesianStableFamily G j)
  (k : V ⟶ U)

private abbrev P (g n : ℕ) := stableMarkedFamilyPseudofunctor g n

/-- The true restriction of a marked isomorphism along two possibly different structure maps. -/
theorem actualStablePullHom_composite :
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := P g n)
        (M₁ := F) (M₂ := G) (f₁ := i) (f₂ := j) e k (k ≫ i) (k ≫ j) rfl rfl =
      (cartesianStableFamilyComposition i k).inv.app F ≫
        (cartesianStableFamilyFunctor k).map e ≫
          (cartesianStableFamilyComposition j k).hom.app G := by
  let H := P g n
  let f : H.obj (.mk (op S)) := F
  let g' : H.obj (.mk (op T)) := G
  have ci := H.mapComp'_eq_mapComp i.op.toLoc k.op.toLoc
  have cj := H.mapComp'_eq_mapComp j.op.toLoc k.op.toLoc
  have cF := congrArg (fun a => a.hom.toNatTrans.app f) ci
  have cG := congrArg (fun a => a.inv.toNatTrans.app g') cj
  exact congrArg₂ (fun a b => a ≫ (cartesianStableFamilyFunctor k).map e ≫ b) cF cG

/-- Changing either base triangle transports exactly the corresponding end of the arrow. -/
theorem actualStablePullHom_triangles (i' : V ⟶ S) (j' : V ⟶ T)
    (hi : k ≫ i = i') (hj : k ≫ j = j') :
    let α := (cartesianStableFamilyComposition i k).app F ≪≫
      eqToIso (congrArg (cartesianStableFamily F) hi)
    let β := (cartesianStableFamilyComposition j k).app G ≪≫
      eqToIso (congrArg (cartesianStableFamily G) hj)
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := P g n)
        (M₁ := F) (M₂ := G) (f₁ := i) (f₂ := j) e k i' j' hi hj =
      α.inv ≫ (cartesianStableFamilyFunctor k).map e ≫ β.hom := by
  subst i' j'
  simpa only [Iso.trans_inv, Iso.trans_hom, eqToIso.inv, eqToIso.hom, eqToHom_refl,
    Category.id_comp, Category.comp_id] using! actualStablePullHom_composite F G i j e k

end WP.AlgebraicGeometry.MarkedCurves

end

/-! Reading original stable descent data in a specified marked chart on a single covering scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite

namespace WP.AlgebraicGeometry.MarkedCurves

variable {g n : ℕ} {S T U V : Scheme.{0}} (v : T ⟶ S)

/-- Original stable-family descent data on a one-member cover. -/
abbrev ActualStableSingleCoverData (g n : ℕ) :=
  (stableMarkedFamilyPseudofunctor g n).DescentData (fun _ : Unit => v)

variable (D : ActualStableSingleCoverData v g n) {F : StableMarkedCurveFamily T g n}
  (α : (show StableMarkedCurveFamily T g n from D.obj ()) ≅ F)

/-- The given descent map, expressed through the actual marked comparison on the cover. -/
def actualStableSingleCoverTransition (q : U ⟶ S) (i j : U ⟶ T)
    (hi : i ≫ v = q) (hj : j ≫ v = q) :
    cartesianStableFamily F i ⟶ cartesianStableFamily F j :=
  (cartesianStableFamilyFunctor i).map α.inv ≫
    D.hom q (i₁ := ()) (i₂ := ()) i j hi hj ≫ (cartesianStableFamilyFunctor j).map α.hom

/-- The original three-member composition holds in this same marked chart. -/
theorem actualStableSingleCoverTransition_comp (q : U ⟶ S) (i j l : U ⟶ T)
    (hi : i ≫ v = q) (hj : j ≫ v = q) (hl : l ≫ v = q) :
    actualStableSingleCoverTransition v D α q i j hi hj ≫
      actualStableSingleCoverTransition v D α q j l hj hl =
    actualStableSingleCoverTransition v D α q i l hi hl := by
  let a : StableMarkedCurveFamily T g n := D.obj ()
  let ij : cartesianStableFamily a i ⟶ cartesianStableFamily a j :=
    D.hom q (i₁ := ()) (i₂ := ()) i j hi hj
  let jl : cartesianStableFamily a j ⟶ cartesianStableFamily a l :=
    D.hom q (i₁ := ()) (i₂ := ()) j l hj hl
  let il : cartesianStableFamily a i ⟶ cartesianStableFamily a l :=
    D.hom q (i₁ := ()) (i₂ := ()) i l hi hl
  have hh : ij ≫ jl = il :=
    D.hom_comp q (i₁ := ()) (i₂ := ()) (i₃ := ()) i j l hi hj hl
  change ((cartesianStableFamilyFunctor i).map α.inv ≫ ij ≫
      (cartesianStableFamilyFunctor j).map α.hom) ≫
      (cartesianStableFamilyFunctor j).map α.inv ≫ jl ≫ (cartesianStableFamilyFunctor l).map α.hom =
    (cartesianStableFamilyFunctor i).map α.inv ≫ il ≫ (cartesianStableFamilyFunctor l).map α.hom
  simp only [Category.assoc, Iso.map_hom_inv_id_assoc, reassoc_of% hh]

/-- The chart expression restricts by the actual two-triangle restriction of the
stable-family pseudofunctor on every test scheme. -/
theorem actualStableSingleCoverTransition_pull (q : U ⟶ S) (i j : U ⟶ T)
    (hi : i ≫ v = q) (hj : j ≫ v = q) (k : V ⟶ U) (q' : V ⟶ S) (i' j' : V ⟶ T)
    (hq : k ≫ q = q') (hki : k ≫ i = i') (hkj : k ≫ j = j')
    (hi' : i' ≫ v = q') (hj' : j' ≫ v = q') :
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := stableMarkedFamilyPseudofunctor g n)
      (M₁ := F) (M₂ := F) (f₁ := i) (f₂ := j)
      (actualStableSingleCoverTransition v D α q i j hi hj) k i' j' hki hkj =
      actualStableSingleCoverTransition v D α q' i' j' hi' hj' := by
  subst q' i' j'
  let a : StableMarkedCurveFamily T g n := D.obj ()
  let m : cartesianStableFamily a i ⟶ cartesianStableFamily a j :=
    D.hom q (i₁ := ()) (i₂ := ()) i j hi hj
  let m' : cartesianStableFamily a (k ≫ i) ⟶ cartesianStableFamily a (k ≫ j) :=
    D.hom (k ≫ q) (i₁ := ()) (i₂ := ()) (k ≫ i) (k ≫ j) hi' hj'
  have hm : (cartesianStableFamilyComposition i k).inv.app a ≫
      (cartesianStableFamilyFunctor k).map m ≫
      (cartesianStableFamilyComposition j k).hom.app a = m' := by
    rw [← actualStablePullHom_composite]
    exact D.pullHom_hom k q (k ≫ q) rfl (i₁ := ()) (i₂ := ()) i j hi hj
      (k ≫ i) (k ≫ j) rfl rfl
  rw [actualStablePullHom_composite]
  let c := cartesianStableFamilyComposition i k (g := g) (n := n)
  let d := cartesianStableFamilyComposition j k (g := g) (n := n)
  have ha : (cartesianStableFamilyFunctor (k ≫ i)).map α.inv ≫ c.inv.app a =
      c.inv.app F ≫ (cartesianStableFamilyFunctor k).map
        ((cartesianStableFamilyFunctor i).map α.inv) := c.inv.naturality α.inv
  have hb : (cartesianStableFamilyFunctor k).map ((cartesianStableFamilyFunctor j).map α.hom) ≫
      d.hom.app F = d.hom.app a ≫ (cartesianStableFamilyFunctor (k ≫ j)).map α.hom :=
    d.hom.naturality α.hom
  change c.inv.app F ≫ (cartesianStableFamilyFunctor k).map
      ((cartesianStableFamilyFunctor i).map α.inv ≫ m ≫
        (cartesianStableFamilyFunctor j).map α.hom) ≫ d.hom.app F =
    (cartesianStableFamilyFunctor (k ≫ i)).map α.inv ≫ m' ≫
      (cartesianStableFamilyFunctor (k ≫ j)).map α.hom
  rw [← hm]
  simp only [Functor.map_comp, Category.assoc, hb]
  rw [← Category.assoc (c.inv.app F), ← ha, Category.assoc]

end WP.AlgebraicGeometry.MarkedCurves

end

/-! A genuine overlap comparison gives an isomorphism of the entire original descent data. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace WP.AlgebraicGeometry.MarkedCurves

variable {g n : ℕ} {S T U : Scheme.{0}} (v : T ⟶ S)
  (D E : ActualStableSingleCoverData v g n)
  (α : (show StableMarkedCurveFamily T g n from D.obj ()) ≅
    (show StableMarkedCurveFamily T g n from E.obj ()))
  (i j : U ⟶ T) (q : U ⟶ S) (hi : i ≫ v = q) (hj : j ≫ v = q)
  (hp : IsPullback i j v v)
  (he : actualStableSingleCoverTransition v D α q i j hi hj =
    E.hom q (i₁ := ()) (i₂ := ()) i j hi hj)

include hp he in
/-- Pulling the original prescribed transition equality back from the actual double overlap
gives the transition equality for every test scheme and its pair of lifts. -/
theorem actualStableSingleCoverTransition_eq_on_tests {V : Scheme.{0}}
    (t : V ⟶ S) (r s : V ⟶ T) (hr : r ≫ v = t) (hs : s ≫ v = t) :
    actualStableSingleCoverTransition v D α t r s hr hs =
      E.hom t (i₁ := ()) (i₂ := ()) r s hr hs := by
  let k := hp.lift r s (hr.trans hs.symm)
  have hki : k ≫ i = r := hp.lift_fst _ _ _
  have hkj : k ≫ j = s := hp.lift_snd _ _ _
  have hk : k ≫ q = t := by rw [← hi, ← Category.assoc, hki, hr]
  rw [← actualStableSingleCoverTransition_pull v D α q i j hi hj k t r s hk hki hkj hr hs, he]
  exact E.pullHom_hom k q t hk (i₁ := ()) (i₂ := ()) i j hi hj r s hki hkj

/-- The comparison on the actual covering family is an isomorphism of descent data.
No separate compatibility assumptions on non-affine test schemes are needed. -/
def actualStableSingleCoverIsoOfOverlap : D ≅ E := by
  refine Pseudofunctor.DescentData.isoMk (fun a => by cases a; exact α) ?_
  rintro V t ⟨⟩ ⟨⟩ r s hr hs
  let A : StableMarkedCurveFamily T g n := D.obj ()
  let B : StableMarkedCurveFamily T g n := E.obj ()
  let a : cartesianStableFamily A r ⟶ cartesianStableFamily A s :=
    D.hom t (i₁ := ()) (i₂ := ()) r s hr hs
  let b : cartesianStableFamily B r ⟶ cartesianStableFamily B s :=
    E.hom t (i₁ := ()) (i₂ := ()) r s hr hs
  have h : (cartesianStableFamilyFunctor r).map α.inv ≫ a ≫
      (cartesianStableFamilyFunctor s).map α.hom = b :=
    actualStableSingleCoverTransition_eq_on_tests v D E α i j q hi hj hp he t r s hr hs
  change (cartesianStableFamilyFunctor r).map α.hom ≫ b =
    a ≫ (cartesianStableFamilyFunctor s).map α.hom
  rw [← h, Iso.map_hom_inv_id_assoc]

end WP.AlgebraicGeometry.MarkedCurves

end
