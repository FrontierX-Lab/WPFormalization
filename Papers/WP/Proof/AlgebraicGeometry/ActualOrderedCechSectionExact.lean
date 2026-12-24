import Papers.WP.Proof.AlgebraicGeometry.ActualOrderedCechPositiveMap
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-! Passage from an original affine section sequence to its ordered Čech complexes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.AffineH1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [CommRing K] {X : Scheme.{0}} {m : ℕ} (U : Fin m → X.Opens)

private abbrev CS (F : TopCat.Sheaf (ModuleCat K) X) := actualFiniteOrderedCechComplex F U

/-- A sheaf restriction induces the actual ordered Čech comparison in every degree. -/
def actualOrderedCechHom {F G : TopCat.Sheaf (ModuleCat K) X} (a : F ⟶ G) : CS U F ⟶ CS U G where
  f n := ConcreteCategory.ofHom (C := ModuleCat K) (X := (CS U F).X n) (Y := (CS U G).X n)
    (actualFiniteOrderedCechMap a U n)
  comm' i j h := by
    change i + 1 = j at h
    subst j
    apply ConcreteCategory.hom_ext
    exact fun x => (actualFiniteOrderedCechMap_d a U i x).symm

private abbrev cechHom {F G : TopCat.Sheaf (ModuleCat K) X} (a : F ⟶ G) := actualOrderedCechHom U a

variable {F G H W : TopCat.Sheaf (ModuleCat K) X} (f : F ⟶ G) (g : F ⟶ H) (a : G ⟶ W) (b : H ⟶ W)

private abbrev M := CS U G ⨯ CS U H
private abbrev enter : CS U F ⟶ M (G := G) (H := H) U := prod.lift (cechHom U f) (cechHom U g)
private abbrev leave : M (G := G) (H := H) U ⟶ CS U W :=
  prod.fst ≫ cechHom U a - prod.snd ≫ cechHom U b
private abbrev degree (n : ℕ) := HomologicalComplex.eval (ModuleCat K) (ComplexShape.up ℕ) n

private def midIso (n : ℕ) :
    (M (G := G) (H := H) U).X n ≅ ModuleCat.of K ((CS U G).X n × (CS U H).X n) :=
  PreservesLimitPair.iso (degree (K := K) n) (CS U G) (CS U H) ≪≫
    IsLimit.conePointUniqueUpToIso (limit.isLimit _)
      (ModuleCat.binaryProductLimitCone ((CS U G).X n) ((CS U H).X n)).isLimit

private theorem mid_inv_fst (n : ℕ) :
    (midIso (G := G) (H := H) U n).inv ≫ (prod.fst : M (G := G) (H := H) U ⟶ CS U G).f n =
      ModuleCat.ofHom (LinearMap.fst K ((CS U G).X n) ((CS U H).X n)) := by
  change (midIso (G := G) (H := H) U n).inv ≫ (degree (K := K) n).map prod.fst = _
  unfold midIso
  rw [Iso.trans_inv, Category.assoc, PreservesLimitPair.iso_inv_fst]
  exact IsLimit.conePointUniqueUpToIso_inv_comp _ _ (⟨WalkingPair.left⟩ : Discrete WalkingPair)

private theorem mid_inv_snd (n : ℕ) :
    (midIso (G := G) (H := H) U n).inv ≫ (prod.snd : M (G := G) (H := H) U ⟶ CS U H).f n =
      ModuleCat.ofHom (LinearMap.snd K ((CS U G).X n) ((CS U H).X n)) := by
  change (midIso (G := G) (H := H) U n).inv ≫ (degree (K := K) n).map prod.snd = _
  unfold midIso
  rw [Iso.trans_inv, Category.assoc, PreservesLimitPair.iso_inv_snd]
  exact IsLimit.conePointUniqueUpToIso_inv_comp _ _ (⟨WalkingPair.right⟩ : Discrete WalkingPair)

private theorem enter_apply (n : ℕ) (x : (CS U F).X n) :
    (midIso (G := G) (H := H) U n).hom ((enter U f g).f n x) =
      ((cechHom U f).f n x, (cechHom U g).f n x) := by
  let e := midIso (G := G) (H := H) U n
  have h₁ := ConcreteCategory.congr_hom (mid_inv_fst (G := G) (H := H) U n)
    (e.hom ((enter U f g).f n x))
  have h₂ := ConcreteCategory.congr_hom (mid_inv_snd (G := G) (H := H) U n)
    (e.hom ((enter U f g).f n x))
  change (prod.fst : M (G := G) (H := H) U ⟶ CS U G).f n
    (e.inv (e.hom ((enter U f g).f n x))) = _ at h₁
  change (prod.snd : M (G := G) (H := H) U ⟶ CS U H).f n
    (e.inv (e.hom ((enter U f g).f n x))) = _ at h₂
  rw [Iso.hom_inv_id_apply] at h₁ h₂
  apply Prod.ext
  · refine h₁.symm.trans ?_
    change ((enter U f g ≫ prod.fst).f n) x = _
    rw [prod.lift_fst]
  · refine h₂.symm.trans ?_
    change ((enter U f g ≫ prod.snd).f n) x = _
    rw [prod.lift_snd]

private theorem leave_apply (n : ℕ) (x : (CS U G).X n × (CS U H).X n) :
    (leave U a b).f n ((midIso (G := G) (H := H) U n).inv x) =
      (cechHom U a).f n x.1 - (cechHom U b).f n x.2 := by
  let e := midIso (G := G) (H := H) U n
  have h₁ : (prod.fst : M (G := G) (H := H) U ⟶ CS U G).f n (e.inv x) = x.1 :=
    ConcreteCategory.congr_hom (mid_inv_fst (G := G) (H := H) U n) x
  have h₂ : (prod.snd : M (G := G) (H := H) U ⟶ CS U H).f n (e.inv x) = x.2 :=
    ConcreteCategory.congr_hom (mid_inv_snd (G := G) (H := H) U n) x
  change (cechHom U a).f n ((prod.fst : M (G := G) (H := H) U ⟶ CS U G).f n (e.inv x)) -
    (cechHom U b).f n ((prod.snd : M (G := G) (H := H) U ⟶ CS U H).f n (e.inv x)) = _
  rw [h₁, h₂]

private abbrev pair (V : X.Opens) (x : F.obj.obj (op V)) : G.obj.obj (op V) × H.obj.obj (op V) :=
  (f.hom.app (op V) x, g.hom.app (op V) x)

private abbrev difference (V : X.Opens)
    (x : G.obj.obj (op V) × H.obj.obj (op V)) : W.obj.obj (op V) :=
  a.hom.app (op V) x.1 - b.hom.app (op V) x.2

def ActualOrderedCechSectionwiseExact : Prop := ∀ V : X.Opens, IsAffineOpen V →
    Function.Injective (pair f g V) ∧ Function.Exact (pair f g V) (difference a b V) ∧
      Function.Surjective (difference a b V)

variable (hSections : ActualOrderedCechSectionwiseExact f g a b)

private abbrev T (n : ℕ) := {s : Fin (n + 1) → Fin m // StrictMono s}
private abbrev Utuple {n : ℕ} (s : T (m := m) n) := ⨅ i, U (s.val i)

include hSections in
private theorem comp_zero [X.IsSeparated] (hAffine : ∀ i, IsAffineOpen (U i)) :
    enter U f g ≫ leave U a b = 0 := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro x
  funext s
  let e := midIso (G := G) (H := H) U n
  change (leave U a b).f n ((enter U f g).f n x) s = 0
  rw [← show e.inv (e.hom ((enter U f g).f n x)) = _ from Iso.hom_inv_id_apply _ _,
    leave_apply, enter_apply]
  change difference a b (Utuple U s) (pair f g (Utuple U s) (x s)) = 0
  exact ((hSections (Utuple U s)
    (IsAffineOpen.iInf (fun i => hAffine (s.val i)))).2.1 _).mpr ⟨_, rfl⟩

/-- The actual degreewise comparison for a sectionwise exact original affine cover. -/
def actualOrderedCechAffineShortComplex [X.IsSeparated] (hAffine : ∀ i, IsAffineOpen (U i)) :
    ShortComplex (CochainComplex (ModuleCat K) ℕ) :=
  ShortComplex.mk (enter U f g) (leave U a b) (comp_zero U f g a b hSections hAffine)

set_option maxHeartbeats 1700000 in
-- Each degree is a product of the actual sections on all finite affine intersections.
/-- On an actual affine cover, the sectionwise exact sequence passes to the
ordered Čech complexes with the same restrictions in every degree. -/
theorem actualOrderedCechAffineShortComplex_shortExact [X.IsSeparated]
    (hAffine : ∀ i, IsAffineOpen (U i)) :
    (actualOrderedCechAffineShortComplex U f g a b hSections hAffine).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  classical
  let e := midIso (G := G) (H := H) U n
  let into := (enter U f g).f n
  let out := (leave U a b).f n
  have h (s : T (m := m) n) :=
    hSections (Utuple U s) (IsAffineOpen.iInf (fun i => hAffine (s.val i)))
  have readInto (x : (CS U F).X n) (s : T (m := m) n) :
      ((e.hom (into x)).1 s, (e.hom (into x)).2 s) = pair f g (Utuple U s) (x s) := by
    exact congrArg (fun v => (v.1 s, v.2 s)) (enter_apply U f g n x)
  have readOut (x : (CS U G).X n × (CS U H).X n) (s : T (m := m) n) :
      out (e.inv x) s = difference a b (Utuple U s) (x.1 s, x.2 s) := by
    exact congrArg (fun v => v s) (leave_apply U a b n x)
  refine ModuleCat.shortComplex_shortExact _ ?_ ?_ ?_
  · change Function.Exact into out
    intro x
    constructor
    · intro hx
      let y := e.hom x
      have hZero (s : T (m := m) n) : difference a b (Utuple U s) (y.1 s, y.2 s) = 0 := by
        rw [← readOut y s]
        change out (e.inv (e.hom x)) s = 0
        rewrite [Iso.hom_inv_id_apply, hx]
        change (0 : ∀ t : T (m := m) n, W.obj.obj (op (Utuple U t))) s = 0
        rfl
      let z : (CS U F).X n := fun s => ((h s).2.1 _).mp (hZero s) |>.choose
      have hz (s : T (m := m) n) : pair f g (Utuple U s) (z s) = (y.1 s, y.2 s) :=
        ((h s).2.1 _).mp (hZero s) |>.choose_spec
      refine ⟨z, e.toLinearEquiv.injective ?_⟩
      change e.hom (into z) = y
      apply Prod.ext <;> funext s
      · exact congrArg Prod.fst ((readInto z s).trans (hz s))
      · exact congrArg Prod.snd ((readInto z s).trans (hz s))
    · rintro ⟨y, rfl⟩
      exact ConcreteCategory.congr_hom
        (congrArg (fun k => k.f n) (comp_zero U f g a b hSections hAffine)) y
  · change Function.Injective into
    intro x y hxy
    funext s
    apply (h s).1
    rw [← readInto x s, ← readInto y s, hxy]
  · change Function.Surjective out
    intro x
    let y (s : T (m := m) n) := (h s).2.2 (x s) |>.choose
    let z : (CS U G).X n × (CS U H).X n := (fun s => (y s).1, fun s => (y s).2)
    refine ⟨e.inv z, ?_⟩
    funext s
    exact (readOut z s).trans ((h s).2.2 (x s) |>.choose_spec)

end WP.AlgebraicGeometry.MarkedCurves
