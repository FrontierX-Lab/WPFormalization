import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedIsomorphismSheaf
import Papers.WP.Proof.AlgebraicGeometry.StableCartesianCoherentPasting
import Papers.WP.Proof.AlgebraicGeometry.ActualStableSingleCoverOverlapIso
import Mathlib.CategoryTheory.HomCongr

/-! Compatibility of actual marked isomorphism representatives with both base arrows. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Opposite

namespace WP.AlgebraicGeometry.MarkedCurves

variable {g n : ℕ} {S T B U V : Scheme.{0}}

/-- The original marked pullback comparison for a specified base triangle. -/
def actualStableTriangleComparison (F : StableMarkedCurveFamily S g n)
    (a : B ⟶ S) (q : U ⟶ B) (f : U ⟶ S) (h : q ≫ a = f) :
    cartesianStableFamily (cartesianStableFamily F a) q ≅ cartesianStableFamily F f :=
  (cartesianStableFamilyComposition a q).app F ≪≫
    eqToIso (congrArg (cartesianStableFamily F) h)

/-- The comparison on a refined test scheme is compatible with the original associator. -/
theorem actualStableTriangleComparison_paste (F : StableMarkedCurveFamily S g n)
    (a : B ⟶ S) (q : U ⟶ B) (f : U ⟶ S) (h : q ≫ a = f)
    (r : V ⟶ U) (q' : V ⟶ B) (f' : V ⟶ S)
    (hq : r ≫ q = q') (hf : r ≫ f = f') (h' : q' ≫ a = f') :
    actualStableTriangleComparison (cartesianStableFamily F a) q r q' hq ≪≫
        actualStableTriangleComparison F a q' f' h' =
      (cartesianStableFamilyFunctor r).mapIso (actualStableTriangleComparison F a q f h) ≪≫
        actualStableTriangleComparison F f r f' hf := by
  subst q' f f'
  apply Iso.ext
  simpa only [actualStableTriangleComparison, Iso.trans_hom, eqToIso.hom, eqToHom_refl,
    Category.comp_id, Functor.mapIso_hom] using!
      cartesianStableFamily_composition_associative F a q r

/-- Restriction on the actual Zariski sheaf in terms of the specified base triangle. -/
theorem actualStableMarkedIsomorphismSheaf_map_triangle
    (F G : StableMarkedCurveFamily B g n) (q : U ⟶ B) (r : V ⟶ U) (q' : V ⟶ B)
    (hq : r ≫ q = q') (x : cartesianStableFamily F q ⟶ cartesianStableFamily G q) :
    (actualStableMarkedIsomorphismZariskiSheaf F G).obj.map
        (Over.homMk r hq : Over.mk q' ⟶ Over.mk q).op x =
      (actualStableTriangleComparison F q r q' hq).inv ≫
        (cartesianStableFamilyFunctor r).map x ≫
          (actualStableTriangleComparison G q r q' hq).hom := by
  subst q'
  simpa only [actualStableTriangleComparison, Iso.trans_inv, Iso.trans_hom,
    eqToIso.hom, eqToIso.inv, eqToHom_refl, Category.id_comp, Category.comp_id] using!
      actualStableMarkedIsomorphismZariskiSheaf_map_comp F G q r x

variable (F : StableMarkedCurveFamily S g n) (G : StableMarkedCurveFamily T g n)
  (a : B ⟶ S) (b : B ⟶ T) (Y : Over B)

private abbrev H :=
  actualStableMarkedIsomorphismZariskiSheaf (cartesianStableFamily F a) (cartesianStableFamily G b)

/-- Actual points of the isomorphism representative at a chosen test triangle are marked
arrows between the two independently pulled back families. -/
def actualStableIsomorphismRepresentative_testEquiv
    (e : (H F G a b).obj.RepresentableBy Y)
    (q : U ⟶ B) (f : U ⟶ S) (t : U ⟶ T) (hf : q ≫ a = f) (ht : q ≫ b = t) :
    (Over.mk q ⟶ Y) ≃ (cartesianStableFamily F f ⟶ cartesianStableFamily G t) :=
  e.homEquiv.trans ((actualStableTriangleComparison F a q f hf).homCongr
    (actualStableTriangleComparison G b q t ht))

set_option maxHeartbeats 1200000 in
-- The comparison uses two original iterated pullbacks and both prescribed test triangles.
/-- The representative's actual test map along a refinement reads the original pulled back
marked arrow, including transport through equality of the two given base maps. -/
theorem actualStableIsomorphismRepresentative_testEquiv_refine
    (e : (H F G a b).obj.RepresentableBy Y)
    (q : U ⟶ B) (f : U ⟶ S) (t : U ⟶ T) (hf : q ≫ a = f) (ht : q ≫ b = t)
    (r : V ⟶ U) (q' : V ⟶ B) (f' : V ⟶ S) (t' : V ⟶ T)
    (hq : r ≫ q = q') (hF : r ≫ f = f') (hT : r ≫ t = t')
    (hf' : q' ≫ a = f') (ht' : q' ≫ b = t') (x : Over.mk q ⟶ Y) :
    actualStableIsomorphismRepresentative_testEquiv F G a b Y e q' f' t' hf' ht'
        ((Over.homMk r hq : Over.mk q' ⟶ Over.mk q) ≫ x) =
      (actualStableTriangleComparison F f r f' hF).inv ≫
        (cartesianStableFamilyFunctor r).map
          (actualStableIsomorphismRepresentative_testEquiv F G a b Y e q f t hf ht x) ≫
        (actualStableTriangleComparison G t r t' hT).hom := by
  let F₀ := cartesianStableFamily F a
  let G₀ := cartesianStableFamily G b
  let m : cartesianStableFamily F₀ q ⟶ cartesianStableFamily G₀ q := e.homEquiv x
  let CF := actualStableTriangleComparison F a q f hf
  let CG := actualStableTriangleComparison G b q t ht
  let DF := actualStableTriangleComparison F a q' f' hf'
  let DG := actualStableTriangleComparison G b q' t' ht'
  let EF := actualStableTriangleComparison F₀ q r q' hq
  let EG := actualStableTriangleComparison G₀ q r q' hq
  let KF := actualStableTriangleComparison F f r f' hF
  let KG := actualStableTriangleComparison G t r t' hT
  let L := cartesianStableFamilyFunctor (g := g) (n := n) r
  have hi : DF.inv ≫ EF.inv = KF.inv ≫ L.map CF.inv :=
    congrArg Iso.inv (actualStableTriangleComparison_paste F a q f hf r q' f' hq hF hf')
  have hj : EG.hom ≫ DG.hom = L.map CG.hom ≫ KG.hom :=
    congrArg Iso.hom (actualStableTriangleComparison_paste G b q t ht r q' t' hq hT ht')
  have hm : e.homEquiv ((Over.homMk r hq : Over.mk q' ⟶ Over.mk q) ≫ x) =
      EF.inv ≫ L.map m ≫ EG.hom :=
    (e.homEquiv_comp _ x).trans (actualStableMarkedIsomorphismSheaf_map_triangle
      F₀ G₀ q r q' hq m)
  change DF.inv ≫ e.homEquiv ((Over.homMk r hq : Over.mk q' ⟶ Over.mk q) ≫ x) ≫ DG.hom =
    KF.inv ≫ L.map (CF.inv ≫ m ≫ CG.hom) ≫ KG.hom
  rw [hm]
  simp only [Functor.map_comp, Category.assoc, reassoc_of% hi, hj]

end WP.AlgebraicGeometry.MarkedCurves

end

/-! Genuine local recoveries of a stable marked descent datum and their transition arrows. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat

universe w

namespace WP.AlgebraicGeometry.MarkedCurves

variable {g n : ℕ} {S T T' U V : Scheme.{0}} {ι : Type w} {X : ι → Scheme.{0}}
  {f : ∀ i, X i ⟶ S}

private abbrev M (g n : ℕ) := stableMarkedFamilyPseudofunctor g n

/-- The actual comparison of a local object with the prescribed objects, on every test
scheme mapping to that object and a member of the given covering family. -/
structure ActualStableCoverLift (D : (M g n).DescentData f) (p : T ⟶ S)
    (F : StableMarkedCurveFamily T g n) where
  hom {V : Scheme.{0}} (q : V ⟶ S) (x : V ⟶ T) {i : ι} (a : V ⟶ X i)
    (hx : x ≫ p = q) (ha : a ≫ f i = q) :
    cartesianStableFamily F x ⟶
      cartesianStableFamily (show StableMarkedCurveFamily (X i) g n from D.obj i) a
  pull {U V : Scheme.{0}} (k : V ⟶ U) (q : U ⟶ S) (q' : V ⟶ S) (hk : k ≫ q = q')
    (x : U ⟶ T) {i : ι} (a : U ⟶ X i) (hx : x ≫ p = q) (ha : a ≫ f i = q)
    (x' : V ⟶ T) (a' : V ⟶ X i) (hkx : k ≫ x = x') (hka : k ≫ a = a')
    (hx' : x' ≫ p = q') (ha' : a' ≫ f i = q') :
    pullHom (F := M g n) (M₁ := F) (M₂ := D.obj i) (f₁ := x) (f₂ := a)
      (hom q x a hx ha) k x' a' hkx hka = hom q' x' a' hx' ha'
  comp {V : Scheme.{0}} (q : V ⟶ S) (x : V ⟶ T) {i j : ι} (a : V ⟶ X i) (b : V ⟶ X j)
    (hx : x ≫ p = q) (ha : a ≫ f i = q) (hb : b ≫ f j = q) :
    hom q x a hx ha ≫ D.hom q a b ha hb = hom q x b hx hb

namespace ActualStableCoverLift

/-- Each of the originally given members carries its own actual lift. -/
def original (D : (M g n).DescentData f) (i : ι) :
    ActualStableCoverLift D (f i)
      (show StableMarkedCurveFamily (X i) g n from D.obj i) where
  hom := by
    intro V q x j a hx ha
    exact D.hom q x a hx ha
  pull := by
    intro U V k q q' hk x j a hx ha x' a' hkx hka _ _
    exact D.pullHom_hom k q q' hk x a hx ha x' a' hkx hka
  comp := by
    intro V q x j l a b hx ha hb
    exact D.hom_comp q x a b hx ha hb

variable {D : (M g n).DescentData f} {p : T ⟶ S} {p' : T' ⟶ S}
  {F : StableMarkedCurveFamily T g n} {G : StableMarkedCurveFamily T' g n}
  (A : ActualStableCoverLift D p F) (B : ActualStableCoverLift D p' G)

/-- Compare the two genuine families at a test map with a lift to one original member. -/
def transition (q : U ⟶ S) (x : U ⟶ T) (y : U ⟶ T') {i : ι} (a : U ⟶ X i)
    (hx : x ≫ p = q) (hy : y ≫ p' = q) (ha : a ≫ f i = q) :
    cartesianStableFamily F x ⟶ cartesianStableFamily G y :=
  A.hom q x a hx ha ≫ inv (B.hom q y a hy ha)

/-- The comparison is characterized by its action on the original marked arrow. -/
theorem transition_comp (q : U ⟶ S) (x : U ⟶ T) (y : U ⟶ T') {i : ι} (a : U ⟶ X i)
    (hx : x ≫ p = q) (hy : y ≫ p' = q) (ha : a ≫ f i = q) :
    A.transition B q x y a hx hy ha ≫ B.hom q y a hy ha = A.hom q x a hx ha := by
  rw [transition, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- Independence from the chosen member and its point is an equality of marked arrows,
obtained by cancelling the true descent comparison between the two lifts. -/
theorem transition_independent (q : U ⟶ S) (x : U ⟶ T) (y : U ⟶ T')
    {i j : ι} (a : U ⟶ X i) (b : U ⟶ X j) (hx : x ≫ p = q) (hy : y ≫ p' = q)
    (ha : a ≫ f i = q) (hb : b ≫ f j = q) :
    A.transition B q x y a hx hy ha = A.transition B q x y b hx hy hb := by
  apply (cancel_mono (B.hom q y b hy hb)).mp
  rw [transition_comp, ← B.comp q y a b hy ha hb, ← Category.assoc, transition_comp, A.comp]

/-- On every refinement, the actual pullback of the comparison is the comparison on the
refined member. -/
theorem transition_pull (k : V ⟶ U) (q : U ⟶ S) (q' : V ⟶ S) (hk : k ≫ q = q')
    (x : U ⟶ T) (y : U ⟶ T') {i : ι} (a : U ⟶ X i)
    (hx : x ≫ p = q) (hy : y ≫ p' = q) (ha : a ≫ f i = q)
    (x' : V ⟶ T) (y' : V ⟶ T') (a' : V ⟶ X i)
    (hkx : k ≫ x = x') (hky : k ≫ y = y') (hka : k ≫ a = a')
    (hx' : x' ≫ p = q') (hy' : y' ≫ p' = q') (ha' : a' ≫ f i = q') :
    pullHom (F := M g n) (M₁ := F) (M₂ := G) (f₁ := x) (f₂ := y)
        (A.transition B q x y a hx hy ha) k x' y' hkx hky =
      A.transition B q' x' y' a' hx' hy' ha' := by
  apply (cancel_mono (B.hom q' y' a' hy' ha')).mp
  rw [transition_comp, ← A.pull k q q' hk x a hx ha x' a' hkx hka hx' ha',
    ← B.pull k q q' hk y a hy ha y' a' hky hka hy' ha']
  rw [actualStablePullHom_triangles, actualStablePullHom_triangles, actualStablePullHom_triangles]
  dsimp only
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp_assoc, transition_comp]

end ActualStableCoverLift

end WP.AlgebraicGeometry.MarkedCurves

end

/-! Comparing mixed marked arrows with the actual isomorphism sheaf on the test base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat

namespace WP.AlgebraicGeometry.MarkedCurves

variable {g n : ℕ} {S T U V W : Scheme.{0}}
  (F : StableMarkedCurveFamily S g n) (G : StableMarkedCurveFamily T g n)
  (a : U ⟶ S) (b : U ⟶ T) (p : V ⟶ U)

/-- A direct two-leg comparison is a section of the original marked-isomorphism sheaf
on the common test base, by the two actual Cartesian comparison isomorphisms. -/
def actualStableMixedArrowSheafEquiv :
    (cartesianStableFamily F (p ≫ a) ⟶ cartesianStableFamily G (p ≫ b)) ≃
      (cartesianStableFamily (cartesianStableFamily F a) p ⟶
        cartesianStableFamily (cartesianStableFamily G b) p) :=
  ((cartesianStableFamilyComposition a p).app F).symm.homCongr
    ((cartesianStableFamilyComposition b p).app G).symm

/-- The original scheme-level pullback is literally the corresponding indirect section. -/
theorem actualStableMixedArrowSheafEquiv_pull
    (e : cartesianStableFamily F a ⟶ cartesianStableFamily G b) :
    actualStableMixedArrowSheafEquiv F G a b p
        (pullHom (F := M g n) (M₁ := F) (M₂ := G) (f₁ := a) (f₂ := b)
          e p (p ≫ a) (p ≫ b) rfl rfl) =
      (cartesianStableFamilyFunctor p).map e := by
  rw [actualStablePullHom_composite]
  let E := (cartesianStableFamilyComposition a p).app F
  let D := (cartesianStableFamilyComposition b p).app G
  change E.hom ≫ (E.inv ≫ (cartesianStableFamilyFunctor p).map e ≫ D.hom) ≫ D.inv = _
  simp

private theorem compareComposition {C : Type*} [Category C] {X Y Z L : C}
    (α : X ≅ Y) (β : Y ≅ Z) (δ : X ≅ L) (ε : L ≅ Z)
    (h : α ≪≫ β = δ ≪≫ ε) :
    α.inv ≫ δ.hom = β.hom ≫ ε.inv ∧ δ.inv ≫ α.hom = ε.hom ≫ β.inv := by
  have he : α.hom ≫ β.hom = δ.hom ≫ ε.hom := congrArg Iso.hom h
  constructor
  · apply (cancel_epi α.hom).mp
    apply (cancel_mono ε.hom).mp
    simp [he]
  · apply (cancel_epi δ.hom).mp
    apply (cancel_mono β.hom).mp
    simp [he]

set_option maxHeartbeats 1200000 in
-- The square combines two genuine iterated pullbacks along a prescribed test refinement.
/-- Pulling back a section of the actual isomorphism sheaf agrees with the original two-leg
restriction, including the specified map to the common test base. -/
theorem actualStableMixedArrowSheafEquiv_refine (r : W ⟶ V) (q : W ⟶ U) (h : r ≫ p = q)
    (e : cartesianStableFamily F (p ≫ a) ⟶ cartesianStableFamily G (p ≫ b)) :
    (actualStableMarkedIsomorphismZariskiSheaf
      (cartesianStableFamily F a) (cartesianStableFamily G b)).obj.map
        (Over.homMk r h : Over.mk q ⟶ Over.mk p).op
        (actualStableMixedArrowSheafEquiv F G a b p e) =
      actualStableMixedArrowSheafEquiv F G a b q
        (pullHom (F := M g n) (M₁ := F) (M₂ := G) (f₁ := p ≫ a) (f₂ := p ≫ b)
          e r (q ≫ a) (q ≫ b) (by rw [← Category.assoc, h]) (by rw [← Category.assoc, h])) := by
  have ha : r ≫ p ≫ a = q ≫ a := by rw [← Category.assoc, h]
  have hb : r ≫ p ≫ b = q ≫ b := by rw [← Category.assoc, h]
  let E := (cartesianStableFamilyComposition a p).app F
  let E' := (cartesianStableFamilyComposition a q).app F
  let D := (cartesianStableFamilyComposition b p).app G
  let D' := (cartesianStableFamilyComposition b q).app G
  let I := actualStableTriangleComparison (cartesianStableFamily F a) p r q h
  let J := actualStableTriangleComparison (cartesianStableFamily G b) p r q h
  let A := actualStableTriangleComparison F (p ≫ a) r (q ≫ a) ha
  let B := actualStableTriangleComparison G (p ≫ b) r (q ≫ b) hb
  let L := cartesianStableFamilyFunctor (g := g) (n := n) r
  have hw₁ : I ≪≫ E' = L.mapIso E ≪≫ A := by
    simpa only [actualStableTriangleComparison, Iso.trans_refl, eqToIso_refl] using!
      actualStableTriangleComparison_paste F a p (p ≫ a) rfl r q (q ≫ a) h ha rfl
  have hw₂ : J ≪≫ D' = L.mapIso D ≪≫ B := by
    simpa only [actualStableTriangleComparison, Iso.trans_refl, eqToIso_refl] using!
      actualStableTriangleComparison_paste G b p (p ≫ b) rfl r q (q ≫ b) h hb rfl
  have hi : I.inv ≫ L.map E.hom = E'.hom ≫ A.inv :=
    (compareComposition I E' (L.mapIso E) A hw₁).1
  have hj : L.map D.inv ≫ J.hom = B.hom ≫ D'.inv :=
    (compareComposition J D' (L.mapIso D) B hw₂).2
  rw [actualStableMarkedIsomorphismSheaf_map_triangle, actualStablePullHom_triangles]
  change I.inv ≫ L.map (E.hom ≫ e ≫ D.inv) ≫ J.hom =
    E'.hom ≫ (A.inv ≫ L.map e ≫ B.hom) ≫ D'.inv
  simp only [Functor.map_comp, Category.assoc, reassoc_of% hi, hj]

end WP.AlgebraicGeometry.MarkedCurves

end

/-! Gluing the true comparison between two local models using the original fppf prestack. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat

universe w

namespace WP.AlgebraicGeometry.MarkedCurves

variable {g n : ℕ} {S T T' U : Scheme.{0}} {ι : Type w} {X : ι → Scheme.{0}}
  {f : ∀ i, X i ⟶ S}

/-- All actual factorizations through a member of the original cover. -/
structure ActualStableLiftIndex (f : ∀ i, X i ⟶ S) (q : U ⟶ S) where
  Y : Scheme.{0}
  member : ι
  base : Y ⟶ U
  point : Y ⟶ X member
  comm : point ≫ f member = base ≫ q

variable (hf : Sieve.ofArrows X f ∈ Scheme.fppfTopology S) (q : U ⟶ S)

include hf in
/-- The family of all these actual factorizations covers the test scheme. -/
theorem actualStableLiftIndex_cover :
    Sieve.ofArrows (fun i : ActualStableLiftIndex f q => i.Y) (fun i => i.base) ∈
      Scheme.fppfTopology U := by
  apply Scheme.fppfTopology.superset_covering _ (Scheme.fppfTopology.pullback_stable q hf)
  intro Y a ha
  obtain ⟨i, b, h⟩ := Sieve.ofArrows.exists (show Sieve.ofArrows X f (a ≫ q) from ha)
  exact Sieve.ofArrows_mk (fun i : ActualStableLiftIndex f q => i.Y)
    (fun i => i.base) ⟨Y, i, a, b, h.symm⟩

namespace ActualStableCoverLift

variable {D : (M g n).DescentData f} {p : T ⟶ S} {p' : T' ⟶ S}
  {F : StableMarkedCurveFamily T g n} {G : StableMarkedCurveFamily T' g n}
  (A : ActualStableCoverLift D p F) (B : ActualStableCoverLift D p' G)
  (x : U ⟶ T) (y : U ⟶ T') (hx : x ≫ p = q) (hy : y ≫ p' = q)

private abbrev I := ActualStableLiftIndex f q
private abbrev H := (M g n).presheafHom (cartesianStableFamily F x) (cartesianStableFamily G y)

/-- The comparison at a pair of lifts has its actual value on each member. -/
def onMember (i : I (f := f) q) :=
  A.transition B (i.base ≫ q) (i.base ≫ x) (i.base ≫ y) i.point
    (by rw [Category.assoc, hx]) (by rw [Category.assoc, hy]) i.comm

private def sectionAt (i : I (f := f) q) :
    (H (F := F) (G := G) x y).obj (op (Over.mk i.base)) :=
  actualStableMixedArrowSheafEquiv F G x y i.base (onMember q A B x y hx hy i)

private theorem sectionAt_restrict (i : I (f := f) q) (Z : Over U) (r : Z ⟶ Over.mk i.base) :
    (H (F := F) (G := G) x y).map r.op (sectionAt q A B x y hx hy i) =
      actualStableMixedArrowSheafEquiv F G x y Z.hom
        (A.transition B (Z.hom ≫ q) (Z.hom ≫ x) (Z.hom ≫ y) (r.left ≫ i.point)
          (by rw [Category.assoc, hx]) (by rw [Category.assoc, hy])
          (by rw [Category.assoc, i.comm, ← Category.assoc,
            show r.left ≫ i.base = Z.hom from Over.w r])) := by
  have hr : r.left ≫ i.base = Z.hom := Over.w r
  refine (actualStableMixedArrowSheafEquiv_refine F G x y i.base r.left Z.hom hr
    (onMember q A B x y hx hy i)).trans ?_
  apply congrArg (actualStableMixedArrowSheafEquiv F G x y Z.hom)
  exact A.transition_pull B r.left (i.base ≫ q) (Z.hom ≫ q) (by rw [← Category.assoc, hr])
    (i.base ≫ x) (i.base ≫ y) i.point (by rw [Category.assoc, hx]) (by rw [Category.assoc, hy])
    i.comm _ _ _ (by rw [← Category.assoc, hr]) (by rw [← Category.assoc, hr]) rfl
    (by rw [Category.assoc, hx]) (by rw [Category.assoc, hy])
    (by rw [Category.assoc, i.comm, ← Category.assoc, hr])

private abbrev family (i : I (f := f) q) := i.base

private theorem compatible :
    Presieve.Arrows.Compatible (H (F := F) (G := G) x y)
      (X := fun i : I (f := f) q => Over.mk i.base) (B := Over.mk (𝟙 U))
      (fun i => Over.homMk i.base) (sectionAt q A B x y hx hy) := by
  intro i j Z r s _
  rw [sectionAt_restrict, sectionAt_restrict]
  apply congrArg (actualStableMixedArrowSheafEquiv F G x y Z.hom)
  exact A.transition_independent B _ _ _ _ _ _ _ _ _

include hf in
/-- The actual fppf prestack descends the whole comparison uniquely from all member lifts. -/
theorem existsUnique_transition :
    ∃! e : cartesianStableFamily F x ⟶ cartesianStableFamily G y,
      ∀ i : I (f := f) q,
        pullHom (F := M g n) (M₁ := F) (M₂ := G) (f₁ := x) (f₂ := y)
            e i.base (i.base ≫ x) (i.base ≫ y) rfl rfl =
          onMember q A B x y hx hy i := by
  let : (M g n).IsPrestack Scheme.fppfTopology := stableMarkedFamily_isPrestack_fppf g n
  let s := family (f := f) q
  let c := Pseudofunctor.DescentData.subtypeCompatibleHomEquiv (M g n) s
    (M := cartesianStableFamily F x) (N := cartesianStableFamily G y)
    ⟨sectionAt q A B x y hx hy, compatible q A B x y hx hy⟩
  let L := (M g n).fullyFaithfulToDescentData s (actualStableLiftIndex_cover hf q)
  refine ⟨L.preimage c, fun i => ?_, fun e he => L.map_injective ?_⟩
  · apply (actualStableMixedArrowSheafEquiv F G x y i.base).injective
    rw [actualStableMixedArrowSheafEquiv_pull]
    exact congrArg (fun d => d.hom i) (L.map_preimage c)
  · rw [L.map_preimage]
    apply Pseudofunctor.DescentData.hom_ext
    intro i
    exact (actualStableMixedArrowSheafEquiv_pull F G x y i.base e).symm.trans
      (congrArg (actualStableMixedArrowSheafEquiv F G x y i.base) (he i))

end ActualStableCoverLift

end WP.AlgebraicGeometry.MarkedCurves

end
