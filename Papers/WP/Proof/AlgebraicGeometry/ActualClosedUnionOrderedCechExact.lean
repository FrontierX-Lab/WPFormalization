import Papers.WP.Proof.AlgebraicGeometry.ActualClosedUnionGroundLinearSectionExact
import Papers.WP.Proof.AlgebraicGeometry.ActualOrderedCechDegreeZero
import Papers.WP.Proof.AlgebraicGeometry.ActualOrderedCechPositiveMap
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.LinearAlgebra.Dimension.Finrank

/-! Degreewise Mayer–Vietoris for the actual original finite affine
ordered Čech cover of a closed union. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.AffineH1 Scheme.IdealSheafData

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [CommRing K] {X : Scheme.{0}} {m : ℕ} (U : Fin m → X.Opens)

private abbrev CS (F : TopCat.Sheaf (ModuleCat K) X) := actualFiniteOrderedCechComplex F U

private def cechHom {F G : TopCat.Sheaf (ModuleCat K) X} (a : F ⟶ G) :
    CS U F ⟶ CS U G where
  f n := ConcreteCategory.ofHom (C := ModuleCat K)
    (X := (CS U F).X n) (Y := (CS U G).X n) (actualFiniteOrderedCechMap a U n)
  comm' i j h := by
    change i + 1 = j at h
    subst j
    apply ConcreteCategory.hom_ext
    exact fun x => (actualFiniteOrderedCechMap_d a U i x).symm

variable (q : X ⟶ Spec (CommRingCat.of K)) (I J : X.IdealSheafData)

private abbrev C₀ := CS U (affineGroundStructureModuleSheaf q)
private abbrev CI := CS U (actualClosedPartGroundStructureSheaf q I)
private abbrev CJ := CS U (actualClosedPartGroundStructureSheaf q J)
private abbrev CW := CS U (actualClosedPartGroundStructureSheaf q (I ⊔ J))
private abbrev left := cechHom U (actualClosedPartGroundStructureRestriction q I)
private abbrev right := cechHom U (actualClosedPartGroundStructureRestriction q J)
private abbrev leftOver :=
  cechHom U (actualClosedPartGroundStructureInclusion q (le_sup_left : I ≤ I ⊔ J))
private abbrev rightOver :=
  cechHom U (actualClosedPartGroundStructureInclusion q (le_sup_right : J ≤ I ⊔ J))

private abbrev eval (n : ℕ) := HomologicalComplex.eval (ModuleCat K) (ComplexShape.up ℕ) n
private abbrev Cmid := CI U q I ⨯ CJ U q J
private abbrev ToMid : C₀ U q ⟶ Cmid U q I J := prod.lift (left U q I) (right U q J)
private abbrev FromMid : Cmid U q I J ⟶ CW U q I J :=
  prod.fst ≫ leftOver U q I J - prod.snd ≫ rightOver U q I J

private def midIso (n : ℕ) :
    (Cmid U q I J).X n ≅ ModuleCat.of K ((CI U q I).X n × (CJ U q J).X n) :=
  PreservesLimitPair.iso (eval (K := K) n) (CI U q I) (CJ U q J) ≪≫
    IsLimit.conePointUniqueUpToIso (limit.isLimit _)
      (ModuleCat.binaryProductLimitCone ((CI U q I).X n) ((CJ U q J).X n)).isLimit

private theorem midIso_inv_fst (n : ℕ) :
    (midIso U q I J n).inv ≫ (prod.fst : Cmid U q I J ⟶ CI U q I).f n =
      ModuleCat.ofHom (LinearMap.fst K ((CI U q I).X n) ((CJ U q J).X n)) := by
  change (midIso U q I J n).inv ≫ (eval (K := K) n).map prod.fst = _
  unfold midIso
  rw [Iso.trans_inv, Category.assoc, PreservesLimitPair.iso_inv_fst]
  exact IsLimit.conePointUniqueUpToIso_inv_comp _ _ (⟨WalkingPair.left⟩ : Discrete WalkingPair)

private theorem midIso_inv_snd (n : ℕ) :
    (midIso U q I J n).inv ≫ (prod.snd : Cmid U q I J ⟶ CJ U q J).f n =
      ModuleCat.ofHom (LinearMap.snd K ((CI U q I).X n) ((CJ U q J).X n)) := by
  change (midIso U q I J n).inv ≫ (eval (K := K) n).map prod.snd = _
  unfold midIso
  rw [Iso.trans_inv, Category.assoc, PreservesLimitPair.iso_inv_snd]
  exact IsLimit.conePointUniqueUpToIso_inv_comp _ _ (⟨WalkingPair.right⟩ : Discrete WalkingPair)

private abbrev T (n : ℕ) := {s : Fin (n + 1) → Fin m // StrictMono s}
private abbrev W {n : ℕ} (s : T (m := m) n) := ⨅ i, U (s.val i)

private theorem toMid_apply (n : ℕ) (x : (C₀ U q).X n) :
    (midIso U q I J n).hom ((ToMid U q I J).f n x) =
      ((left U q I).f n x, (right U q J).f n x) := by
  let e := midIso U q I J n
  have h₁ := ConcreteCategory.congr_hom (midIso_inv_fst U q I J n)
    (e.hom ((ToMid U q I J).f n x))
  have h₂ := ConcreteCategory.congr_hom (midIso_inv_snd U q I J n)
    (e.hom ((ToMid U q I J).f n x))
  change (prod.fst : Cmid U q I J ⟶ CI U q I).f n (e.inv (e.hom ((ToMid U q I J).f n x))) =
    (e.hom ((ToMid U q I J).f n x)).1 at h₁
  change (prod.snd : Cmid U q I J ⟶ CJ U q J).f n (e.inv (e.hom ((ToMid U q I J).f n x))) =
    (e.hom ((ToMid U q I J).f n x)).2 at h₂
  rw [Iso.hom_inv_id_apply] at h₁ h₂
  apply Prod.ext
  · refine h₁.symm.trans ?_
    change ((ToMid U q I J ≫ prod.fst).f n) x = _
    rw [prod.lift_fst]
  · refine h₂.symm.trans ?_
    change ((ToMid U q I J ≫ prod.snd).f n) x = _
    rw [prod.lift_snd]

private theorem fromMid_apply (n : ℕ) (x : (CI U q I).X n × (CJ U q J).X n) :
    (FromMid U q I J).f n ((midIso U q I J n).inv x) =
      (leftOver U q I J).f n x.1 - (rightOver U q I J).f n x.2 := by
  have h₁ := ConcreteCategory.congr_hom (midIso_inv_fst U q I J n) x
  have h₂ := ConcreteCategory.congr_hom (midIso_inv_snd U q I J n) x
  change (leftOver U q I J).f n
    ((prod.fst : Cmid U q I J ⟶ CI U q I).f n ((midIso U q I J n).inv x)) -
      (rightOver U q I J).f n
        ((prod.snd : Cmid U q I J ⟶ CJ U q J).f n ((midIso U q I J n).inv x)) = _
  have e₁ : (prod.fst : Cmid U q I J ⟶ CI U q I).f n ((midIso U q I J n).inv x) = x.1 := h₁
  have e₂ : (prod.snd : Cmid U q I J ⟶ CJ U q J).f n ((midIso U q I J n).inv x) = x.2 := h₂
  rw [e₁, e₂]

private theorem comp_zero : ToMid U q I J ≫ FromMid U q I J = 0 := by
  ext n x
  funext s
  change (FromMid U q I J).f n ((ToMid U q I J).f n x) s = 0
  rw [← show (midIso U q I J n).inv ((midIso U q I J n).hom ((ToMid U q I J).f n x)) = _
    from Iso.hom_inv_id_apply _ _, fromMid_apply, toMid_apply]
  change (leftOver U q I J).f n ((left U q I).f n x) s -
    (rightOver U q I J).f n ((right U q J).f n x) s = 0
  rw [sub_eq_zero]
  have h₁ := subschemeι_app_inclusion (le_sup_left : I ≤ I ⊔ J) (W U s)
  have h₂ := subschemeι_app_inclusion (le_sup_right : J ≤ I ⊔ J) (W U s)
  change (actualClosedPartGroundStructureInclusion q le_sup_left).hom.app (op (W U s))
      ((actualClosedPartGroundStructureRestriction q I).hom.app (op (W U s)) (x s)) =
    (actualClosedPartGroundStructureInclusion q le_sup_right).hom.app (op (W U s))
      ((actualClosedPartGroundStructureRestriction q J).hom.app (op (W U s)) (x s))
  simp only [actualClosedPartGroundStructureInclusion_app]
  rw [actualClosedPartGroundStructureRestriction_app q I (W U s) (x s),
    actualClosedPartGroundStructureRestriction_app q J (W U s) (x s)]
  exact ConcreteCategory.congr_hom (h₁.trans h₂.symm) (x s)

/-- The degreewise original ground-linear restrictions and difference
give the comparison of the ordered Čech complexes of a closed union. -/
def actualClosedUnionOrderedCechShortComplex :
    ShortComplex (CochainComplex (ModuleCat K) ℕ) :=
  ShortComplex.mk (ToMid U q I J) (FromMid U q I J) (comp_zero U q I J)

private theorem toMid_component (n : ℕ) (x : (C₀ U q).X n) (s : T (m := m) n) :
    (((midIso U q I J n).hom ((ToMid U q I J).f n x)).1 s,
      ((midIso U q I J n).hom ((ToMid U q I J).f n x)).2 s) =
      actualClosedUnionSectionPair I J (W U s) (x s) := by
  rw [toMid_apply]
  change ((actualClosedPartGroundStructureRestriction q I).hom.app (op (W U s)) (x s),
    (actualClosedPartGroundStructureRestriction q J).hom.app (op (W U s)) (x s)) = _
  rw [actualClosedPartGroundStructureRestriction_app q I (W U s) (x s),
    actualClosedPartGroundStructureRestriction_app q J (W U s) (x s)]
  rfl

private theorem fromMid_component (n : ℕ) (x : (CI U q I).X n × (CJ U q J).X n)
    (s : T (m := m) n) :
    (FromMid U q I J).f n ((midIso U q I J n).inv x) s =
      actualClosedUnionSectionDifference I J (W U s) (x.1 s, x.2 s) := by
  rw [fromMid_apply]
  change (actualClosedPartGroundStructureInclusion q le_sup_left).hom.app
      (op (W U s)) (x.1 s) -
    (actualClosedPartGroundStructureInclusion q le_sup_right).hom.app
      (op (W U s)) (x.2 s) = _
  simp only [actualClosedPartGroundStructureInclusion_app]
  rfl

set_option maxHeartbeats 1300000 in
-- Each strictly ordered intersection uses its own original affine section sequence.
/-- The actual ordered Čech complex of an original affine cover of a
schematic closed union has a short exact comparison to the closed-part
complexes and their schematic intersection complex. -/
theorem actualClosedUnionOrderedCech_shortExact [X.IsSeparated]
    (hIJ : I ⊓ J = ⊥) (hAffine : ∀ i, IsAffineOpen (U i)) :
    (actualClosedUnionOrderedCechShortComplex U q I J).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  classical
  let e := midIso U q I J n
  let f := (ToMid U q I J).f n
  let g := (FromMid U q I J).f n
  have h (s : T (m := m) n) :=
    actualClosedUnionAffineSection_shortExact I J (W U s) hIJ
      (IsAffineOpen.iInf (fun i => hAffine (s.val i)))
  refine ModuleCat.shortComplex_shortExact _ ?_ ?_ ?_
  · change Function.Exact f g
    intro z
    constructor
    · intro hz
      let y := e.hom z
      have hZero (s : T (m := m) n) :
          actualClosedUnionSectionDifference I J (W U s) (y.1 s, y.2 s) = 0 := by
        rw [← fromMid_component U q I J n y s]
        change g (e.inv (e.hom z)) s = 0
        rw [Iso.hom_inv_id_apply, hz]
        rfl
      let x : (C₀ U q).X n := fun s => ((h s).2.1 _).mp (hZero s) |>.choose
      have hx (s : T (m := m) n) :
          actualClosedUnionSectionPair I J (W U s) (x s) = (y.1 s, y.2 s) :=
        ((h s).2.1 _).mp (hZero s) |>.choose_spec
      refine ⟨x, e.toLinearEquiv.injective ?_⟩
      change e.hom (f x) = y
      apply Prod.ext <;> funext s
      · exact congrArg Prod.fst ((toMid_component U q I J n x s).trans (hx s))
      · exact congrArg Prod.snd ((toMid_component U q I J n x s).trans (hx s))
    · rintro ⟨x, rfl⟩
      exact ConcreteCategory.congr_hom (congrArg (fun a => a.f n) (comp_zero U q I J)) x
  · change Function.Injective f
    intro x y hxy
    funext s
    apply (h s).1
    rw [← toMid_component U q I J n x s, ← toMid_component U q I J n y s]
    exact congrArg (fun z : (Cmid U q I J).X n => ((e.hom z).1 s, (e.hom z).2 s)) hxy
  · change Function.Surjective g
    intro z
    let w (s : T (m := m) n) := (h s).2.2 (z s) |>.choose
    let y : (CI U q I).X n × (CJ U q J).X n := (fun s => (w s).1, fun s => (w s).2)
    refine ⟨e.inv y, ?_⟩
    funext s
    exact (fromMid_component U q I J n y s).trans ((h s).2.2 (z s) |>.choose_spec)

private abbrev H0 := HomologicalComplex.homologyFunctor (ModuleCat K) (ComplexShape.up ℕ) 0

private def midH0Iso :
    (Cmid U q I J).homology 0 ≅ ModuleCat.of K ((CI U q I).homology 0 × (CJ U q J).homology 0) :=
  PreservesLimitPair.iso (H0 (K := K)) (CI U q I) (CJ U q J) ≪≫
    IsLimit.conePointUniqueUpToIso (limit.isLimit _)
      (ModuleCat.binaryProductLimitCone ((CI U q I).homology 0) ((CJ U q J).homology 0)).isLimit

private theorem midH0Iso_inv_fst :
    (midH0Iso U q I J).inv ≫ HomologicalComplex.homologyMap
      (prod.fst : Cmid U q I J ⟶ CI U q I) 0 =
        ModuleCat.ofHom (LinearMap.fst K ((CI U q I).homology 0) ((CJ U q J).homology 0)) := by
  change (midH0Iso U q I J).inv ≫ (H0 (K := K)).map prod.fst = _
  unfold midH0Iso
  rw [Iso.trans_inv, Category.assoc, PreservesLimitPair.iso_inv_fst]
  exact IsLimit.conePointUniqueUpToIso_inv_comp _ _ (⟨WalkingPair.left⟩ : Discrete WalkingPair)

private theorem midH0Iso_inv_snd :
    (midH0Iso U q I J).inv ≫ HomologicalComplex.homologyMap
      (prod.snd : Cmid U q I J ⟶ CJ U q J) 0 =
        ModuleCat.ofHom (LinearMap.snd K ((CI U q I).homology 0) ((CJ U q J).homology 0)) := by
  change (midH0Iso U q I J).inv ≫ (H0 (K := K)).map prod.snd = _
  unfold midH0Iso
  rw [Iso.trans_inv, Category.assoc, PreservesLimitPair.iso_inv_snd]
  exact IsLimit.conePointUniqueUpToIso_inv_comp _ _ (⟨WalkingPair.right⟩ : Discrete WalkingPair)

private abbrev topH0 (L : X.IdealSheafData) (hCover : iSup U = ⊤) :=
  actualFiniteOrderedCechTopEquivHomologyZero (actualClosedPartGroundStructureSheaf q L) U hCover

private def globalMiddleH0Equiv (hCover : iSup U = ⊤) :
    ((actualClosedPartGroundStructureSheaf q I).obj.obj (op ⊤) ×
      (actualClosedPartGroundStructureSheaf q J).obj.obj (op ⊤)) ≃ₗ[K] (Cmid U q I J).homology 0 :=
  (topH0 U q I hCover).prodCongr (topH0 U q J hCover) ≪≫ₗ
    (midH0Iso U q I J).symm.toLinearEquiv

private theorem h0_inclusion {L M : X.IdealSheafData} (h : L ≤ M) (hCover : iSup U = ⊤)
    (a : (actualClosedPartGroundStructureSheaf q L).obj.obj (op ⊤)) :
    HomologicalComplex.homologyMap (cechHom U (actualClosedPartGroundStructureInclusion q h)) 0
        (topH0 U q L hCover a) =
      topH0 U q M hCover ((actualClosedPartGroundStructureInclusion q h).hom.app (op ⊤) a) := by
  apply actualFiniteOrderedCechTopEquivHomologyZero_map
  funext s
  exact ConcreteCategory.congr_hom
    ((actualClosedPartGroundStructureInclusion q h).hom.naturality
      (homOfLE (show W U s ≤ ⊤ from le_top)).op) a

set_option maxHeartbeats 950000 in
-- Compute each projection on its actual class of restricted sections.
private theorem globalDifference_homology_commutes (hCover : iSup U = ⊤)
    (z : (actualClosedPartGroundStructureSheaf q I).obj.obj (op ⊤) ×
      (actualClosedPartGroundStructureSheaf q J).obj.obj (op ⊤)) :
    HomologicalComplex.homologyMap (FromMid U q I J) 0 (globalMiddleH0Equiv U q I J hCover z) =
      topH0 U q (I ⊔ J) hCover (actualClosedUnionSectionDifferenceLinear q I J ⊤ z) := by
  let L := topH0 U q I hCover z.1
  let R := topH0 U q J hCover z.2
  let e := midH0Iso U q I J
  let g₁ : Cmid U q I J ⟶ CW U q I J := prod.fst ≫ leftOver U q I J
  let g₂ : Cmid U q I J ⟶ CW U q I J := prod.snd ≫ rightOver U q I J
  have hg : HomologicalComplex.homologyMap (FromMid U q I J) 0 =
      HomologicalComplex.homologyMap g₁ 0 - HomologicalComplex.homologyMap g₂ 0 :=
    (H0 (K := K)).map_sub (f := g₁) (g := g₂)
  rw [hg]
  change (HomologicalComplex.homologyMap (prod.fst ≫ leftOver U q I J) 0) (e.inv (L, R)) -
    (HomologicalComplex.homologyMap (prod.snd ≫ rightOver U q I J) 0) (e.inv (L, R)) = _
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp]
  have h₁ := ConcreteCategory.congr_hom (midH0Iso_inv_fst U q I J) (L, R)
  have h₂ := ConcreteCategory.congr_hom (midH0Iso_inv_snd U q I J) (L, R)
  change HomologicalComplex.homologyMap (prod.fst : Cmid U q I J ⟶ CI U q I) 0
    (e.inv (L, R)) = L at h₁
  change HomologicalComplex.homologyMap (prod.snd : Cmid U q I J ⟶ CJ U q J) 0
    (e.inv (L, R)) = R at h₂
  change HomologicalComplex.homologyMap (leftOver U q I J) 0
      (HomologicalComplex.homologyMap (prod.fst : Cmid U q I J ⟶ CI U q I) 0 (e.inv (L, R))) -
    HomologicalComplex.homologyMap (rightOver U q I J) 0
      (HomologicalComplex.homologyMap (prod.snd : Cmid U q I J ⟶ CJ U q J) 0 (e.inv (L, R))) = _
  rw [h₁, h₂]
  change HomologicalComplex.homologyMap (leftOver U q I J) 0 (topH0 U q I hCover z.1) -
    HomologicalComplex.homologyMap (rightOver U q I J) 0 (topH0 U q J hCover z.2) = _
  rw [h0_inclusion U q le_sup_left hCover z.1, h0_inclusion U q le_sup_right hCover z.2]
  exact (map_sub (topH0 U q (I ⊔ J) hCover) _ _).symm

/-- The image of the original difference on global sections and its
degree-zero Čech homology image have the same dimension over the ground. -/
theorem actualClosedUnionOrderedCech_finrank_range_homologyZero (hCover : iSup U = ⊤) :
    Module.finrank K (LinearMap.range (HomologicalComplex.homologyMap
      (actualClosedUnionOrderedCechShortComplex U q I J).g 0).hom) =
        Module.finrank K (LinearMap.range (actualClosedUnionSectionDifferenceLinear q I J ⊤)) := by
  let d := actualClosedUnionSectionDifferenceLinear q I J ⊤
  let e := topH0 U q (I ⊔ J) hCover
  let g := (HomologicalComplex.homologyMap (FromMid U q I J) 0).hom
  change Module.finrank K (LinearMap.range g) = Module.finrank K (LinearMap.range d)
  have hm : (LinearMap.range d).map e.toLinearMap = LinearMap.range g := by
    ext z
    constructor
    · rintro ⟨w, ⟨a, rfl⟩, rfl⟩
      exact ⟨globalMiddleH0Equiv U q I J hCover a,
        globalDifference_homology_commutes U q I J hCover a⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨a, rfl⟩ := (globalMiddleH0Equiv U q I J hCover).surjective x
      exact ⟨d a, ⟨a, rfl⟩, (globalDifference_homology_commutes U q I J hCover a).symm⟩
  rw [← hm]
  exact LinearEquiv.finrank_map_eq e _

end WP.AlgebraicGeometry.MarkedCurves
