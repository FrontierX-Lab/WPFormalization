import Papers.WP.Proof.AlgebraicGeometry.StableMarkedModuliPseudofunctor
import Mathlib.CategoryTheory.Sites.Descent.DescentData

/-! The canonical descent comparisons of the actual stable marked family
pseudofunctor on the underlying total schemes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.Geometry.Prestable

universe w

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S T U X : Scheme.{0}} {g n : ℕ}

private abbrev M (g n : ℕ) := stableMarkedFamilyPseudofunctor g n

/-- A refinement of a base arrow induces the indicated map between the
two actual pullbacks of a total scheme. -/
def markedCartesianRestriction (p : X ⟶ S) (f : T ⟶ S) (a : U ⟶ T) (q : U ⟶ S)
    (h : a ≫ f = q) : pullback p q ⟶ pullback p f :=
  pullback.lift (pullback.fst p q) (pullback.snd p q ≫ a) (by
    rw [Category.assoc, h, pullback.condition])

@[reassoc]
theorem markedCartesianRestriction_fst (p : X ⟶ S) (f : T ⟶ S) (a : U ⟶ T) (q : U ⟶ S)
    (h : a ≫ f = q) :
    markedCartesianRestriction p f a q h ≫ pullback.fst p f = pullback.fst p q :=
  pullback.lift_fst _ _ _

private def stableMarkedComparison (F : StableMarkedCurveFamily S g n)
    (f : T ⟶ S) (a : U ⟶ T) (q : U ⟶ S) (h : a ≫ f = q) :
    cartesianStableFamily F q ≅ cartesianStableFamily (cartesianStableFamily F f) a :=
  (Cat.Hom.toNatIso ((M g n).mapComp' f.op.toLoc a.op.toLoc q.op.toLoc
    (by subst q; rfl))).app F

private theorem stableMarkedComparison_composite (F : StableMarkedCurveFamily S g n)
    (f : T ⟶ S) (a : U ⟶ T) :
    stableMarkedComparison F f a (a ≫ f) rfl =
      ((cartesianStableFamilyComposition f a).app F).symm := by
  let E := M g n
  let t : E.obj (.mk (op S)) := F
  have hc : E.mapComp' f.op.toLoc a.op.toLoc (f.op.toLoc ≫ a.op.toLoc) rfl =
      E.mapComp f.op.toLoc a.op.toLoc := E.mapComp'_eq_mapComp _ _
  exact congrArg (fun c => (Cat.Hom.toNatIso c).app t) hc

private theorem stableMarkedComparison_hom_fst (F : StableMarkedCurveFamily S g n)
    (f : T ⟶ S) (a : U ⟶ T) (q : U ⟶ S) (h : a ≫ f = q) :
    (stableMarkedComparison F f a q h).hom.iso.hom ≫
      pullback.fst (pullback.snd F.prestable.projection f) a =
      markedCartesianRestriction F.prestable.projection f a q h := by
  subst q
  rw [stableMarkedComparison_composite]
  let p := F.prestable.projection
  change (iteratedPullbackIso p f a).inv ≫ pullback.fst (pullback.snd p f) a =
    markedCartesianRestriction p f a (a ≫ f) rfl
  rw [(iteratedPullbackIso p f a).inv_comp_eq]
  apply pullback.hom_ext
  · simp only [Category.assoc, markedCartesianRestriction_fst, iteratedPullbackIso_fst]
  · simp only [Category.assoc, markedCartesianRestriction, pullback.lift_snd, pullback.condition]
    rw [← Category.assoc (iteratedPullbackIso p f a).hom, iteratedPullbackIso_snd]

private theorem stableMarkedComparison_inv_fst (F : StableMarkedCurveFamily S g n)
    (f : T ⟶ S) (a : U ⟶ T) (q : U ⟶ S) (h : a ≫ f = q) :
    (stableMarkedComparison F f a q h).inv.iso.hom ≫ pullback.fst F.prestable.projection q =
      pullback.fst (pullback.snd F.prestable.projection f) a ≫
        pullback.fst F.prestable.projection f := by
  subst q
  rw [stableMarkedComparison_composite]
  exact iteratedPullbackIso_fst F.prestable.projection f a

set_option maxHeartbeats 1200000 in
/-- A compatible morphism of canonical stable-family descent data agrees
on the actual source scheme after projecting to the original target. -/
theorem stableMarkedDescentMap_totalCompatibility {ι : Type w} {B : ι → Scheme.{0}}
    (f : ∀ i, B i ⟶ S) (F G : StableMarkedCurveFamily S g n)
    (m : ((M g n).toDescentData f).obj F ⟶ ((M g n).toDescentData f).obj G)
    {i j : ι} (q : U ⟶ S) (a : U ⟶ B i) (b : U ⟶ B j)
    (ha : a ≫ f i = q) (hb : b ≫ f j = q) :
    markedCartesianRestriction F.prestable.projection (f i) a q ha ≫
      (m.hom i).iso.hom ≫ pullback.fst G.prestable.projection (f i) =
    markedCartesianRestriction F.prestable.projection (f j) b q hb ≫
      (m.hom j).iso.hom ≫ pullback.fst G.prestable.projection (f j) := by
  let p := F.prestable.projection
  let p' := G.prestable.projection
  let sF := stableMarkedComparison F (f i) a q ha
  let tF := stableMarkedComparison F (f j) b q hb
  let sG := stableMarkedComparison G (f i) a q ha
  let tG := stableMarkedComparison G (f j) b q hb
  let mi : cartesianStableFamily F (f i) ⟶ cartesianStableFamily G (f i) := m.hom i
  let mj : cartesianStableFamily F (f j) ⟶ cartesianStableFamily G (f j) := m.hom j
  let ma := (cartesianStableFamilyFunctor a).map mi
  let mb := (cartesianStableFamilyFunctor b).map mj
  have h := m.comm q a b ha hb
  change ma ≫ sG.inv ≫ tG.hom = (sF.inv ≫ tF.hom) ≫ mb at h
  have h' : sF.hom ≫ ma ≫ sG.inv = tF.hom ≫ mb ≫ tG.inv := by
    calc
      _ = sF.hom ≫ (ma ≫ sG.inv ≫ tG.hom) ≫ tG.inv := by simp
      _ = sF.hom ≫ ((sF.inv ≫ tF.hom) ≫ mb) ≫ tG.inv :=
        congrArg (fun v => sF.hom ≫ v ≫ tG.inv) h
      _ = _ := by simp
  have h'' := congrArg
    (fun v : cartesianStableFamily F q ⟶ cartesianStableFamily G q =>
      v.iso.hom ≫ pullback.fst p' q) h'
  change sF.hom.iso.hom ≫ ma.iso.hom ≫ sG.inv.iso.hom ≫ pullback.fst p' q =
    tF.hom.iso.hom ≫ mb.iso.hom ≫ tG.inv.iso.hom ≫ pullback.fst p' q at h''
  have hma : ma.iso.hom ≫ pullback.fst (pullback.snd p' (f i)) a =
      pullback.fst (pullback.snd p (f i)) a ≫ mi.iso.hom :=
    MarkedFamilyIso.cartesian_hom_fst mi a _ _
  have hmb : mb.iso.hom ≫ pullback.fst (pullback.snd p' (f j)) b =
      pullback.fst (pullback.snd p (f j)) b ≫ mj.iso.hom :=
    MarkedFamilyIso.cartesian_hom_fst mj b _ _
  rwa [stableMarkedComparison_inv_fst, stableMarkedComparison_inv_fst,
    ← Category.assoc ma.iso.hom, hma, ← Category.assoc mb.iso.hom, hmb,
    Category.assoc, Category.assoc,
    ← Category.assoc sF.hom.iso.hom, stableMarkedComparison_hom_fst,
    ← Category.assoc tF.hom.iso.hom, stableMarkedComparison_hom_fst] at h''

/-- For a base refinement the canonical pullHom construction projects to
the same actual total-scheme map as restricting the original morphism. -/
theorem stableMarkedPullHomRestriction_fst
    {S' : Scheme.{0}} (F : StableMarkedCurveFamily S g n)
    (G : StableMarkedCurveFamily S' g n) (f : T ⟶ S) (f' : T ⟶ S')
    (z : cartesianStableFamily F f ⟶ cartesianStableFamily G f')
    (a : U ⟶ T) (q : U ⟶ S) (q' : U ⟶ S')
    (hq : a ≫ f = q) (hq' : a ≫ f' = q') :
    let z' : cartesianStableFamily F q ⟶ cartesianStableFamily G q' :=
      Pseudofunctor.LocallyDiscreteOpToCat.pullHom
        (F := M g n) (M₁ := F) (M₂ := G) (f₁ := f) (f₂ := f') z a q q' hq hq'
    z'.iso.hom ≫ pullback.fst G.prestable.projection q' =
      markedCartesianRestriction F.prestable.projection f a q hq ≫
        z.iso.hom ≫ pullback.fst G.prestable.projection f' := by
  let p := F.prestable.projection
  let p' := G.prestable.projection
  let s := stableMarkedComparison F f a q hq
  let t := stableMarkedComparison G f' a q' hq'
  let za := (cartesianStableFamilyFunctor a).map z
  change s.hom.iso.hom ≫ za.iso.hom ≫ t.inv.iso.hom ≫ pullback.fst p' q' =
    markedCartesianRestriction p f a q hq ≫ z.iso.hom ≫ pullback.fst p' f'
  have hz : za.iso.hom ≫ pullback.fst (pullback.snd p' f') a =
      pullback.fst (pullback.snd p f) a ≫ z.iso.hom :=
    MarkedFamilyIso.cartesian_hom_fst z a _ _
  rw [stableMarkedComparison_inv_fst, ← Category.assoc za.iso.hom, hz,
    Category.assoc, ← Category.assoc s.hom.iso.hom, stableMarkedComparison_hom_fst]

/-- The canonical descent transition between the two original Cartesian
families has the same total-space projection to the original stable curve. -/
theorem stableMarkedCanonicalDescentTransition_fst {ι : Type w} {B : ι → Scheme.{0}}
    (f : ∀ i, B i ⟶ S) (F : StableMarkedCurveFamily S g n)
    {i j : ι} (q : U ⟶ S) (a : U ⟶ B i) (b : U ⟶ B j)
    (ha : a ≫ f i = q) (hb : b ≫ f j = q) :
    let e : cartesianStableFamily (cartesianStableFamily F (f i)) a ⟶
        cartesianStableFamily (cartesianStableFamily F (f j)) b :=
      (Pseudofunctor.DescentData.ofObj (F := M g n) (f := f) F).hom q a b ha hb
    e.iso.hom ≫ pullback.fst (pullback.snd F.prestable.projection (f j)) b ≫
        pullback.fst F.prestable.projection (f j) =
      pullback.fst (pullback.snd F.prestable.projection (f i)) a ≫
        pullback.fst F.prestable.projection (f i) := by
  let p := F.prestable.projection
  let s := stableMarkedComparison F (f i) a q ha
  let t := stableMarkedComparison F (f j) b q hb
  change (s.inv.iso.hom ≫ t.hom.iso.hom) ≫
    pullback.fst (pullback.snd p (f j)) b ≫ pullback.fst p (f j) =
      pullback.fst (pullback.snd p (f i)) a ≫ pullback.fst p (f i)
  rw [Category.assoc, ← Category.assoc t.hom.iso.hom, stableMarkedComparison_hom_fst,
    markedCartesianRestriction_fst, stableMarkedComparison_inv_fst]

end WP.AlgebraicGeometry.MarkedCurves
