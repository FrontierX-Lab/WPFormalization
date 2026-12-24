import Papers.WP.Proof.AlgebraicGeometry.ActualStableOnePointRepresentableDiagonal
import Papers.WP.Proof.AlgebraicGeometry.ActualStableOnePointParameterProduct
import Papers.WP.Proof.AlgebraicGeometry.ActualWeierstrassNormalizedEtaleProjection

/-! The original representing maps are étale over each affine short Weierstrass chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Polynomial

namespace WP.AlgebraicGeometry.MarkedCurves
open WeierstrassProjective

local notation "ground" => Spec (CommRingCat.of ℂ)
local notation "q" => actualOnePointNormalizedChartGround
local notation "G" => actualOnePointFixedNormalizedEtaleChart

namespace ChartRestriction

variable {S : Scheme.{0}} (p : S ⟶ ground) (F : StableMarkedCurveFamily S 1 1)

private theorem etaleOfSquare {W T Z : Scheme.{0}} (l : Z ⟶ S) (j : T ⟶ S) (m : W ⟶ Z)
    (d : W ⟶ T) (h : IsPullback m d l j)
    (P : (Over Z)ᵒᵖ ⥤ Type) (Y : Over Z) (e : P.RepresentableBy Y) (U : Over W)
    (r : yoneda.obj U ≅ (Over.map m).op ⋙ P)
    (he : Etale (U.hom ≫ d)) :
    Etale (pullback.snd (Y.hom ≫ l) j) := by
  let B := (Over.pullback m).obj Y
  let a : yoneda.obj B ≅ (Over.map m).op ⋙ P :=
    (actualSchemeSliceYonedaRestriction m Y).symm ≪≫
      Functor.isoWhiskerLeft (Over.map m).op e.toIso
  let i := actualSchemeSliceRepresentativeIso a r
  let k := (Over.forget _).mapIso i
  have hk : k.hom ≫ U.hom = pullback.snd Y.hom m := Over.w i.hom
  have hp := (IsPullback.of_hasPullback Y.hom m).paste_vert h
  have h' : Etale (pullback.snd Y.hom m ≫ d) := by
    rw [← hk, Category.assoc]
    infer_instance
  rw [← hp.isoPullback_inv_snd]
  infer_instance

private theorem projectionSquare {T V : Scheme.{0}} (j : T ⟶ S) (d : V ⟶ T)
    (v : V ⟶ Spec (CommRingCat.of ℂ[X])) (h : IsPullback d v (j ≫ p) q)
    (m : V ⟶ pullback p q) (hm : m ≫ pullback.fst p q = d ≫ j)
    (hv : m ≫ pullback.snd p q = v) :
    IsPullback m d (pullback.fst p q) j := by
  apply IsPullback.of_right _ hm (IsPullback.of_hasPullback p q).flip
  rw [hv]
  exact h.flip

private theorem punctured {R : Type} [CommRing R] {A B : R}
    (h : IsUnit A ∨ IsUnit B) (I : Ideal R) (hI : I.IsPrime) : ¬ (A ∈ I ∧ B ∈ I) := by
  rintro ⟨hA, hB⟩
  exact h.elim (fun u => hI.ne_top (I.eq_top_of_isUnit_mem hA u))
    (fun u => hI.ne_top (I.eq_top_of_isUnit_mem hB u))

private theorem unitNat {R : Type} [CommRing R] [Algebra ℂ R] (d : ℕ)
    (hd : (d : ℂ) ≠ 0) : IsUnit (d : R) := by
  simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr hd).map (algebraMap ℂ R)

private abbrev c₁ (R : Type) [CommRing R] (b : Bool) : R[X] := if b then 1 else X
private abbrev c₂ (R : Type) [CommRing R] (b : Bool) : R[X] := if b then X else 1

private theorem unitNormalized (R : Type) [CommRing R] (b : Bool) :
    IsUnit (c₁ R b) ∨ IsUnit (c₂ R b) := by
  cases b <;> simp [c₁, c₂]

private def cubicMap {R T : Type} [CommRing R] [CommRing T]
    [Algebra ℚ R] [Algebra ℚ T] [Algebra R T]
    (A B : R) (a b : T) (ha : algebraMap R T A = a) (hb : algebraMap R T B = b)
    (h : ∀ I : Ideal R, I.IsPrime → ¬ (A ∈ I ∧ B ∈ I))
    (k : ∀ I : Ideal T, I.IsPrime → ¬ (a ∈ I ∧ b ∈ I)) :
    cartesianStableFamily (cubicStableMarkedCurveFamily R A B h) (Spec.algebraMap R T) ≅
      cubicStableMarkedCurveFamily T a b k := by
  subst a b
  exact ((Groupoid.isoEquivHom _ _).symm
    (actualStableShortCubicCartesianIso (U := T) A B h)).symm

variable {R : Type} [CommRing R] [Algebra ℂ R] [Algebra ℚ R[X]]

private abbrev axis (R : Type) [CommRing R] [Algebra ℂ R] :=
  Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap ℂ R)))

private def axisMap (b : Bool) :
    cartesianStableFamily (G b) (axis R) ≅
      cubicStableMarkedCurveFamily R[X] (c₁ R b) (c₂ R b)
        (punctured (unitNormalized R b)) := by
  let : Algebra ℚ ℂ[X] := ((algebraMap ℂ ℂ[X]).comp (algebraMap ℚ ℂ)).toAlgebra
  let : Algebra ℂ[X] R[X] := (Polynomial.mapRingHom (algebraMap ℂ R)).toAlgebra
  have ha : algebraMap ℂ[X] R[X] (c₁ ℂ b) = c₁ R b := by
    change (c₁ ℂ b).map (algebraMap ℂ R) = _
    cases b <;> simp [c₁]
  have hb : algebraMap ℂ[X] R[X] (c₂ ℂ b) = c₂ R b := by
    change (c₂ ℂ b).map (algebraMap ℂ R) = _
    cases b <;> simp [c₂]
  exact cubicMap (c₁ ℂ b) (c₂ ℂ b) (c₁ R b) (c₂ R b) ha hb
    (punctured (unitNormalized ℂ b)) (punctured (unitNormalized R b))

omit [Algebra ℂ R] [Algebra ℚ R[X]] in
private theorem puncturedC {A B : R} (h : IsUnit A ∨ IsUnit B) :
    ∀ I : Ideal R[X], I.IsPrime → ¬ (C A ∈ I ∧ C B ∈ I) :=
  punctured (h.imp (fun u => u.map C) (fun u => u.map C))

private def planeMap [Algebra ℚ R] (A B : R) (h : IsUnit A ∨ IsUnit B) :
    cartesianStableFamily (cubicStableMarkedCurveFamily R A B (punctured h))
        (Spec.algebraMap R R[X]) ≅
      cubicStableMarkedCurveFamily R[X] (C A) (C B) (puncturedC h) :=
  cubicMap A B (C A) (C B) (C_eq_algebraMap A).symm (C_eq_algebraMap B).symm
    (punctured h) (puncturedC h)

private def familyPath {U V W : Scheme.{0}} (H : StableMarkedCurveFamily U 1 1)
    (f : V ⟶ U) (i : W ⟶ V) (k : W ⟶ U) (h : i ≫ f = k) :
    cartesianStableFamily (cartesianStableFamily H f) i ≅ cartesianStableFamily H k :=
  (cartesianStableFamilyComposition f i).app H ≪≫ eqToIso (congrArg (cartesianStableFamily H) h)

/-- On any actual short Weierstrass chart the base change of the representing
projection is étale, for either normalized coefficient. -/
theorem etaleOnChart [Algebra ℚ R] (b : Bool)
    (Y : Over (pullback p q))
    (e : (actualStableChartComparison p q F (G b)).obj.RepresentableBy Y)
    (j : Spec (CommRingCat.of R) ⟶ S) (hj : j ≫ p = Spec.algebraMap ℂ R)
    (A B : R) (hAB : IsUnit A ∨ IsUnit B)
    (c : cartesianStableFamily F j ≅ cubicStableMarkedCurveFamily R A B (punctured hAB)) :
    Etale (pullback.snd (Y.hom ≫ pullback.fst p q) j) := by
  let d := Spec.algebraMap R R[X]
  let l := pullback.fst p q
  let r := pullback.snd p q
  have H : IsPullback d (axis R) (j ≫ p) q := by
    rw [hj]
    exact actualOnePointParameterProduct R
  let m := pullback.lift (d ≫ j) (axis R) (by rw [Category.assoc]; exact H.w)
  have hl : m ≫ l = d ≫ j := pullback.lift_fst _ _ _
  have hr : m ≫ r = axis R := pullback.lift_snd _ _ _
  have hp := projectionSquare p j d (axis R) H m hl hr
  let cF := familyPath F l m (d ≫ j) hl ≪≫
    ((cartesianStableFamilyComposition j d).app F).symm ≪≫
    (cartesianStableFamilyFunctor d).mapIso c ≪≫ planeMap A B hAB
  let cG := familyPath (G b) r m (axis R) hr ≪≫ axisMap (R := R) b
  have h₂ : IsUnit (2 : R[X]) := by
    simpa only [Nat.cast_ofNat] using unitNat (R := R[X]) 2 (by norm_num)
  have h₃ : IsUnit (3 : R[X]) := by
    simpa only [Nat.cast_ofNat] using unitNat (R := R[X]) 3 (by norm_num)
  have h₄ : IsUnit (4 : R) := by
    simpa only [Nat.cast_ofNat] using unitNat (R := R) 4 (by norm_num)
  have h₆ : IsUnit (6 : R) := by
    simpa only [Nat.cast_ofNat] using unitNat (R := R) 6 (by norm_num)
  let U := Over.mk (actualMarkedCubicIsomorphismStructure (C A) (C B) (c₁ R b) (c₂ R b))
  let eU := (actualStableShortCubicDiagonal_representable (C A) (C B) (c₁ R b) (c₂ R b)
    (puncturedC hAB) (punctured (unitNormalized R b)) h₂ h₃).toIso
  let a := eU ≪≫ (actualStableMarkedIsomorphismZariskiSheaf_congr cF cG).symm ≪≫
    (actualStableMarkedIsomorphismZariskiSheaf_cartesian (cartesianStableFamily F l)
      (cartesianStableFamily (G b) r) m).symm
  have he : Etale (U.hom ≫ d) := NormalizedProjection.etale b A B h₄ h₆
  exact etaleOfSquare l j m d hp _ Y e U a he

private theorem etaleOpen (b : Bool)
    (Y : Over (pullback p q))
    (e : (actualStableChartComparison p q F (G b)).obj.RepresentableBy Y) (z : S) :
    ∃ (T : Scheme.{0}) (j : T ⟶ S), IsOpenImmersion j ∧ z ∈ Set.range j ∧
      Etale (pullback.snd (Y.hom ≫ pullback.fst p q) j) := by
  obtain ⟨K, hK, hC, j, A, B, _, _, hj, hz, hp, hAB, _, ⟨c⟩, _⟩ :=
    exists_actualStableOnePointCommonShortSchemeChart p F F z
  let : CommRing K := hK
  let : Algebra ℂ K := hC
  let : Algebra ℚ K := ((algebraMap ℂ K).comp (algebraMap ℚ ℂ)).toAlgebra
  let D := cubicStableMarkedCurveFamily K A B (punctured hAB)
  let a := (Groupoid.isoEquivHom (cartesianStableFamily F j) D).symm c
  exact ⟨_, j, hj, hz, etaleOnChart p F b Y e j hp A B hAB a⟩

/-- The representing map for either normalized chart is étale over every complex test. -/
theorem etale (b : Bool) (Y : Over (pullback p q))
    (e : (actualStableChartComparison p q F (G b)).obj.RepresentableBy Y) :
    Etale (Y.hom ≫ pullback.fst p q) := by
  classical
  choose T j hj hz h using etaleOpen p F b Y e
  let U : S.OpenCover.{0} := Scheme.Cover.mkOfCovers (P := @IsOpenImmersion)
    S T j (fun z => ⟨z, hz z⟩) hj
  rw [IsZariskiLocalAtTarget.iff_of_openCover (P := @Etale) U]
  exact fun i => h i

end ChartRestriction

end WP.AlgebraicGeometry.MarkedCurves
