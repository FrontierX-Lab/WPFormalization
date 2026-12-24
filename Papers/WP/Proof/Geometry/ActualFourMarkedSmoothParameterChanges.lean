import Papers.WP.Proof.Geometry.ProjectiveLineAffineSymmetries

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.UniversalSmoothing
namespace WP.Geometry.SmoothParameterChanges
variable (K : Type) [Field K]
/-- This scalar computation is proved BEFORE instantiating any concrete localization or family. -/
theorem genericEvaluationScale (R : Type) [CommRing R] (a : Rˣ) (r : R) :
    Spec.map (CommRingCat.ofHom (evalRingHom r)) ≫ (UnitConicP1.scaleIso R a).hom =
      Spec.map (CommRingCat.ofHom (evalRingHom ((a : R) * r))) := by
  change Spec.map _ ≫ Spec.map (CommRingCat.ofHom (UnitConicP1.scale R a).toRingHom) = _
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext
    intro c
    change Polynomial.eval r (UnitConicP1.scale R a (C c)) = _
    have hc : UnitConicP1.scale R a (C c) = C c := (UnitConicP1.scale R a).commutes c
    rw [hc]
    simp
  · change Polynomial.eval r (UnitConicP1.scale R a X) = _
    rw [UnitConicP1.scale_X]
    simp

theorem genericLocalZero (R : Type) [CommRing R] (ρ : Polynomial K →+* R) (a : Rˣ) (b : Bool) :
    Spec.map (CommRingCat.ofHom (evalRingHom (0 : R))) ≫ UnitConicP1.conicLocal K R ρ a b =
      P1AffineSymmetries.point K R ρ (!b) 0 := by
  cases b
  · rfl
  · change Spec.map (CommRingCat.ofHom (evalRingHom (0 : R))) ≫
      (UnitConicP1.scaleIso R a).hom ≫ RelativeP1.polynomialChart K R ρ false = _
    rw [← Category.assoc, genericEvaluationScale, mul_zero]
    rfl

theorem genericLocalOne (R : Type) [CommRing R] (ρ : Polynomial K →+* R) (a : Rˣ) (b : Bool) :
    Spec.map (CommRingCat.ofHom (evalRingHom (1 : R))) ≫ UnitConicP1.conicLocal K R ρ a b =
      if b then P1AffineSymmetries.point K R ρ false (a : R)
      else P1AffineSymmetries.point K R ρ true 1 := by
  cases b
  · rfl
  · change Spec.map (CommRingCat.ofHom (evalRingHom (1 : R))) ≫
      (UnitConicP1.scaleIso R a).hom ≫ RelativeP1.polynomialChart K R ρ false = _
    rw [← Category.assoc, genericEvaluationScale, mul_one]
    rfl

abbrev BaseRing := SmoothBaseP1.BaseRing K

def coefficientMap : K →+* BaseRing K := (SmoothBaseP1.parameterMap K).comp C

def parameterValue : Fin 3 → BaseRing K :=
  ![SmoothBaseP1.parameter K, ↑(SmoothBaseP1.parameterUnit K)⁻¹, 1 - SmoothBaseP1.parameter K]

def specialization (i : Fin 3) : Polynomial K →+* BaseRing K :=
  Polynomial.eval₂RingHom (coefficientMap K) (parameterValue K i)

@[simp] theorem specialization_X (i : Fin 3) : specialization K i X = parameterValue K i :=
  Polynomial.eval₂_X _ _

@[simp] theorem specialization_C (i : Fin 3) (c : K) : specialization K i (C c) =
    coefficientMap K c := Polynomial.eval₂_C _ _

theorem specialization_coefficients (i : Fin 3) :
    (specialization K i).comp C = coefficientMap K := by
  apply RingHom.ext
  exact specialization_C K i

theorem specialization_zero : specialization K 0 = SmoothBaseP1.parameterMap K := by
  apply Polynomial.ringHom_ext'
  · exact specialization_coefficients K 0
  · exact specialization_X K 0

theorem unit_one_sub (R : Type) [CommRing R] (a : R) (h : IsUnit (a - 1)) :
    IsUnit (1 - a) := by
  simpa only [neg_sub] using h.neg

theorem inverse_sub_one (R : Type) [CommRing R] (a : Rˣ) :
    (↑a⁻¹ : R) - 1 = ↑a⁻¹ * (1 - ↑a) := by
  rw [mul_sub, mul_one, Units.inv_mul]

theorem parameterValue_isUnit (i : Fin 3) : IsUnit (parameterValue K i) := by
  fin_cases i
  · exact SmoothBaseP1.parameter_isUnit K
  · exact ((SmoothBaseP1.parameterUnit K)⁻¹).isUnit
  · change IsUnit (1 - SmoothBaseP1.parameter K)
    exact unit_one_sub _ _ (SmoothBaseP1.parameter_sub_one_isUnit K)

theorem parameterValue_sub_one_isUnit (i : Fin 3) : IsUnit (parameterValue K i - 1) := by
  fin_cases i
  · exact SmoothBaseP1.parameter_sub_one_isUnit K
  · change IsUnit (↑(SmoothBaseP1.parameterUnit K)⁻¹ - (1 : BaseRing K))
    rw [inverse_sub_one]
    exact ((SmoothBaseP1.parameterUnit K)⁻¹).isUnit.mul (by
      change IsUnit ((1 : BaseRing K) - ↑(SmoothBaseP1.parameterUnit K))
      rw [SmoothBaseP1.parameterUnit_val]
      exact parameterValue_isUnit K 2)
  · change IsUnit (1 - SmoothBaseP1.parameter K - 1)
    convert (SmoothBaseP1.parameter_isUnit K).neg using 1; ring

def parameterUnit (i : Fin 3) : (BaseRing K)ˣ := (parameterValue_isUnit K i).unit

theorem parameterUnit_val (i : Fin 3) : (parameterUnit K i : BaseRing K) =
    BaseChange.scalarValue K (BaseRing K) (specialization K i) := by
  rw [BaseChange.scalarValue, specialization_X]
  exact (parameterValue_isUnit K i).unit_spec

variable (i : Fin 3)

def markedRingMap : OriginalMarkedCartier.markedBaseRing K →+* BaseRing K :=
  IsLocalization.Away.lift (X - 1 : Polynomial K) (by
    change IsUnit (specialization K i (X - 1))
    rw [map_sub, map_one, specialization_X]
    exact parameterValue_sub_one_isUnit K i)

theorem markedRingMap_comp : (markedRingMap K i).comp
    (algebraMap (Polynomial K) (OriginalMarkedCartier.markedBaseRing K)) = specialization K i :=
  IsLocalization.Away.lift_comp _ _

def toMarkedBase : Spec (CommRingCat.of (BaseRing K)) ⟶ ProjectiveMarkedSmoothing.OpenBase K :=
  Spec.map (CommRingCat.ofHom (markedRingMap K i)) ≫ (OriginalMarkedCartier.markedBaseIso K).inv

@[reassoc] theorem toMarkedBase_original : toMarkedBase K i ≫
    ProjectiveMarkedSmoothing.baseEmbedding K =
      Spec.map (CommRingCat.ofHom (specialization K i)) := by
  rw [toMarkedBase, Category.assoc, OriginalMarkedCartier.markedBaseIso_inv_base,
    ← Spec.map_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (markedRingMap_comp K i)

/-- Each parameter change uses the original pointed stable family and its original marks. -/
def pointedFamily := ComponentStability.actualPointedStableFamily K (toMarkedBase K i)
abbrev Curve := Prestable.BaseChangedFamily K (toMarkedBase K i)

def originalFibreIso : Curve K i ≅ BaseChange.Fibre K (BaseRing K) (specialization K i) :=
  Prestable.iteratedPullbackIso (ProjectiveSmoothing.structureMorphism K)
    (ProjectiveMarkedSmoothing.baseEmbedding K) (toMarkedBase K i) ≪≫
      pullback.congrHom rfl (toMarkedBase_original K i)

@[reassoc] theorem originalFibreIso_total : (originalFibreIso K i).hom ≫
    BaseChange.toTotal K (BaseRing K) (specialization K i) =
      Prestable.familyToTotal K (toMarkedBase K i) := by
  simp only [originalFibreIso, Iso.trans_hom, Category.assoc, BaseChange.toTotal,
    BaseChange.fieldPoint, pullback.congrHom_hom, pullback.map, pullback.lift_fst, Category.comp_id]
  exact Prestable.iteratedPullbackIso_fst _ _ _

@[reassoc] theorem originalFibreIso_ground : (originalFibreIso K i).hom ≫
    BaseChange.structureMorphism K (BaseRing K) (specialization K i) =
      Prestable.familyProjection K (toMarkedBase K i) := by
  simp only [originalFibreIso, Iso.trans_hom, Category.assoc, BaseChange.structureMorphism,
    BaseChange.fieldPoint, pullback.congrHom_hom, pullback.map, pullback.lift_snd, Category.comp_id]
  exact Prestable.iteratedPullbackIso_snd _ _ _

@[reassoc] theorem polynomialChart_toOriginal (b : Bool) :
    BaseChange.polynomialChart K (BaseRing K) (specialization K i) b ≫
        (originalFibreIso K i).inv ≫ Prestable.familyToOriginal K (toMarkedBase K i) =
      Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (markedRingMap K i))) ≫
        OriginalMarkedCartier.markedPolynomialChart K b := by
  apply (cancel_mono (ProjectiveMarkedSmoothing.toTotal K)).mp
  rw [Category.assoc, Category.assoc]
  change BaseChange.polynomialChart K (BaseRing K) (specialization K i) b ≫
    (originalFibreIso K i).inv ≫ Prestable.familyToTotal K (toMarkedBase K i) = _
  rw [← originalFibreIso_total, Iso.inv_hom_id_assoc, BaseChange.polynomialChart_total]
  rw [Category.assoc, OriginalMarkedCartier.markedPolynomialChart_total, ← Category.assoc,
    ← Spec.map_comp]
  congr 1
  congr 1
  apply CommRingCat.hom_ext
  change Polynomial.mapRingHom (specialization K i) =
    (Polynomial.mapRingHom (markedRingMap K i)).comp
      (Polynomial.mapRingHom (algebraMap (Polynomial K) (OriginalMarkedCartier.markedBaseRing K)))
  apply RingHom.ext
  intro r
  change Polynomial.map (specialization K i) r =
    Polynomial.map (markedRingMap K i)
      (Polynomial.map (algebraMap (Polynomial K) (OriginalMarkedCartier.markedBaseRing K)) r)
  rw [Polynomial.map_map, markedRingMap_comp]

theorem evaluation_baseChange (r : OriginalMarkedCartier.markedBaseRing K) :
    Spec.map (CommRingCat.ofHom (evalRingHom (markedRingMap K i r))) ≫
      Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (markedRingMap K i))) =
        Spec.map (CommRingCat.ofHom (markedRingMap K i)) ≫
          Spec.map (CommRingCat.ofHom (evalRingHom r)) := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext
    intro c
    simp
  · simp

@[reassoc] theorem chartPoint_originalMark (b d : Bool) :
    Spec.map (CommRingCat.ofHom (evalRingHom (if d then (1 : BaseRing K) else 0))) ≫
        BaseChange.polynomialChart K (BaseRing K) (specialization K i) b ≫
          (originalFibreIso K i).inv =
      Prestable.familyMark K (toMarkedBase K i) (SmoothBaseP1.chartLabel b d) := by
  apply pullback.hom_ext
  · change (_ ≫ _ ≫ _) ≫ Prestable.familyToOriginal K (toMarkedBase K i) =
      Prestable.familyMark K (toMarkedBase K i) (SmoothBaseP1.chartLabel b d) ≫
        Prestable.familyToOriginal K (toMarkedBase K i)
    simp only [Category.assoc]
    rw [polynomialChart_toOriginal, Prestable.familyMark_toOriginal]
    cases d
    · change Spec.map (CommRingCat.ofHom (evalRingHom (0 : BaseRing K))) ≫ _ = _
      rw [← map_zero (markedRingMap K i), ← Category.assoc, evaluation_baseChange,
        Category.assoc, OriginalMarkedCartier.markedPolynomialChart_zero]
      rfl
    · change Spec.map (CommRingCat.ofHom (evalRingHom (1 : BaseRing K))) ≫ _ = _
      rw [← map_one (markedRingMap K i), ← Category.assoc, evaluation_baseChange,
        Category.assoc, OriginalMarkedCartier.markedPolynomialChart_one]
      rfl
  · change (_ ≫ _ ≫ _) ≫ Prestable.familyProjection K (toMarkedBase K i) =
      Prestable.familyMark K (toMarkedBase K i) (SmoothBaseP1.chartLabel b d) ≫
        Prestable.familyProjection K (toMarkedBase K i)
    rw [Prestable.familyMark_section]
    rw [Category.assoc, Category.assoc, ← originalFibreIso_ground, Iso.inv_hom_id_assoc,
      BaseChange.polynomialChart_ground, ← Spec.map_comp]
    change Spec.map (CommRingCat.ofHom
      ((evalRingHom (if d then (1 : BaseRing K) else 0)).comp
        (algebraMap (BaseRing K) (Polynomial (BaseRing K))))) = 𝟙 _
    have h : (evalRingHom (if d then (1 : BaseRing K) else 0)).comp
        (algebraMap (BaseRing K) (Polynomial (BaseRing K))) = RingHom.id _ := by
      apply RingHom.ext
      intro r
      exact Polynomial.eval_C
    rw [h]
    exact Scheme.Spec.map_id _

/-- All three original coefficient actions are identified with the SAME independent relative P1. -/
def lineIso : RelativeP1.Line K (BaseRing K) (specialization K i) ≅ SmoothBaseP1.Line K :=
  pullback.congrHom rfl (by
    change Spec.map (CommRingCat.ofHom ((specialization K i).comp C)) =
      Spec.map (CommRingCat.ofHom (coefficientMap K))
    exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (specialization_coefficients K i))

@[reassoc] theorem lineIso_original : (lineIso K i).hom ≫
    RelativeP1.toLine K (BaseRing K) (SmoothBaseP1.parameterMap K) =
      RelativeP1.toLine K (BaseRing K) (specialization K i) := by
  simp only [lineIso, RelativeP1.toLine, pullback.congrHom_hom, pullback.map,
    pullback.lift_fst, Category.comp_id]

@[reassoc] theorem lineIso_ground : (lineIso K i).hom ≫
    RelativeP1.toBase K (BaseRing K) (SmoothBaseP1.parameterMap K) =
      RelativeP1.toBase K (BaseRing K) (specialization K i) := by
  simp only [lineIso, RelativeP1.toBase, pullback.congrHom_hom, pullback.map,
    pullback.lift_snd, Category.comp_id]

@[reassoc] theorem point_lineIso (b : Bool) (r : BaseRing K) :
    P1AffineSymmetries.point K (BaseRing K) (specialization K i) b r ≫ (lineIso K i).hom =
      SmoothBaseP1.linePoint K b r := by
  apply pullback.hom_ext
  · change (_ ≫ _) ≫ RelativeP1.toLine K (BaseRing K) (SmoothBaseP1.parameterMap K) =
      SmoothBaseP1.linePoint K b r ≫ RelativeP1.toLine K (BaseRing K) (SmoothBaseP1.parameterMap K)
    rw [Category.assoc, lineIso_original, P1AffineSymmetries.point_original]
    change _ = P1AffineSymmetries.point K (BaseRing K) (SmoothBaseP1.parameterMap K) b r ≫ _
    rw [P1AffineSymmetries.point_original, specialization_coefficients]
    rfl
  · change (_ ≫ _) ≫ RelativeP1.toBase K (BaseRing K) (SmoothBaseP1.parameterMap K) =
      SmoothBaseP1.linePoint K b r ≫ RelativeP1.toBase K (BaseRing K) (SmoothBaseP1.parameterMap K)
    rw [Category.assoc, lineIso_ground, P1AffineSymmetries.point_ground]
    exact (P1AffineSymmetries.point_ground K (BaseRing K) (SmoothBaseP1.parameterMap K) b r).symm

/-- The raw trivialization preserves the original order infinity,zero,a_i,one. -/
def rawTrivialization : Curve K i ≅ SmoothBaseP1.Line K := originalFibreIso K i ≪≫
  UnitConicP1.conicIso K (BaseRing K) (specialization K i) (parameterUnit K i)
    (parameterUnit_val K i) ≪≫ lineIso K i

@[reassoc] theorem rawTrivialization_ground : (rawTrivialization K i).hom ≫
    RelativeP1.toBase K (BaseRing K) (SmoothBaseP1.parameterMap K) =
      Prestable.familyProjection K (toMarkedBase K i) := by
  rw [rawTrivialization, Iso.trans_hom, Iso.trans_hom, Category.assoc, Category.assoc,
    lineIso_ground, UnitConicP1.conicIso_hom_ground, originalFibreIso_ground]

theorem evaluation_scale (r : BaseRing K) : Spec.map (CommRingCat.ofHom (evalRingHom r)) ≫
    (UnitConicP1.scaleIso (BaseRing K) (parameterUnit K i)).hom =
      Spec.map (CommRingCat.ofHom (evalRingHom ((parameterUnit K i : BaseRing K) * r))) := by
  change Spec.map _ ≫ Spec.map
    (CommRingCat.ofHom (UnitConicP1.scale (BaseRing K) (parameterUnit K i)).toRingHom) = _
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext
    intro c
    change Polynomial.eval r (UnitConicP1.scale (BaseRing K) (parameterUnit K i) (C c)) = _
    have hc : UnitConicP1.scale (BaseRing K) (parameterUnit K i) (C c) = C c :=
      (UnitConicP1.scale (BaseRing K) (parameterUnit K i)).commutes c
    rw [hc]
    simp
  · change Polynomial.eval r (UnitConicP1.scale (BaseRing K) (parameterUnit K i) X) = _
    rw [UnitConicP1.scale_X]
    simp

/-- A single whole chart triangle prevents repeated unfolding of the concrete pullback producer. -/
@[reassoc] theorem chart_rawTrivialization (b : Bool) :
    BaseChange.polynomialChart K (BaseRing K) (specialization K i) b ≫
        (originalFibreIso K i).inv ≫ (rawTrivialization K i).hom =
      UnitConicP1.conicLocal K (BaseRing K) (specialization K i) (parameterUnit K i) b ≫
        (lineIso K i).hom := by
  simp only [rawTrivialization, Iso.trans_hom, Iso.inv_hom_id_assoc]
  change BaseChange.polynomialChart K (BaseRing K) (specialization K i) b ≫
    UnitConicP1.conicToLine K (BaseRing K) (specialization K i)
      (parameterUnit K i) (parameterUnit_val K i) ≫ (lineIso K i).hom = _
  rw [← Category.assoc, UnitConicP1.polynomialChart_conicToLine]

@[reassoc] theorem chartPoint_rawTrivialization (b d : Bool) :
    Prestable.familyMark K (toMarkedBase K i) (SmoothBaseP1.chartLabel b d) ≫
        (rawTrivialization K i).hom =
      Spec.map (CommRingCat.ofHom (evalRingHom (if d then (1 : BaseRing K) else 0))) ≫
        UnitConicP1.conicLocal K (BaseRing K) (specialization K i) (parameterUnit K i) b ≫
          (lineIso K i).hom := by
  rw [← chartPoint_originalMark]
  simp only [Category.assoc]
  rw [chart_rawTrivialization]

theorem zero_rawTrivialization (b : Bool) :
    Prestable.familyMark K (toMarkedBase K i) (SmoothBaseP1.chartLabel b false) ≫
      (rawTrivialization K i).hom = SmoothBaseP1.linePoint K (!b) 0 := by
  refine (chartPoint_rawTrivialization K i b false).trans ?_
  calc
    _ = (Spec.map (CommRingCat.ofHom (evalRingHom (0 : BaseRing K))) ≫
          UnitConicP1.conicLocal K (BaseRing K) (specialization K i) (parameterUnit K i) b) ≫
            (lineIso K i).hom := (Category.assoc _ _ _).symm
    _ = P1AffineSymmetries.point K (BaseRing K) (specialization K i) (!b) 0 ≫
        (lineIso K i).hom := congrArg (fun f => f ≫ (lineIso K i).hom)
          (genericLocalZero K (BaseRing K) (specialization K i) (parameterUnit K i) b)
    _ = _ := point_lineIso K i (!b) 0

theorem one_rawTrivialization (b : Bool) :
    Prestable.familyMark K (toMarkedBase K i) (SmoothBaseP1.chartLabel b true) ≫
      (rawTrivialization K i).hom =
      SmoothBaseP1.linePoint K false (if b then parameterValue K i else 1) := by
  refine (chartPoint_rawTrivialization K i b true).trans ?_
  calc
    _ = (Spec.map (CommRingCat.ofHom (evalRingHom (1 : BaseRing K))) ≫
          UnitConicP1.conicLocal K (BaseRing K) (specialization K i) (parameterUnit K i) b) ≫
            (lineIso K i).hom := (Category.assoc _ _ _).symm
    _ = (if b then P1AffineSymmetries.point K (BaseRing K) (specialization K i) false
          (parameterUnit K i : BaseRing K)
        else P1AffineSymmetries.point K (BaseRing K) (specialization K i) true 1) ≫
          (lineIso K i).hom := congrArg (fun f => f ≫ (lineIso K i).hom)
            (genericLocalOne K (BaseRing K) (specialization K i) (parameterUnit K i) b)
    _ = _ := by
      cases b
      · exact (point_lineIso K i true 1).trans (SmoothBaseP1.linePoint_one K)
      · exact (point_lineIso K i false (parameterUnit K i : BaseRing K)).trans
          (congrArg (SmoothBaseP1.linePoint K false)
            ((parameterUnit_val K i).trans (specialization_X K i)))

/-- All ORIGINAL whole sections follow from the single proved chart triangle. -/
theorem rawTrivialization_marks :
    (fun j => Prestable.familyMark K (toMarkedBase K i) j ≫ (rawTrivialization K i).hom) =
      ![SmoothBaseP1.linePoint K true 0, SmoothBaseP1.linePoint K false 0,
        SmoothBaseP1.linePoint K false (parameterValue K i), SmoothBaseP1.linePoint K false 1] := by
  funext j
  fin_cases j
  · exact zero_rawTrivialization K i false
  · exact zero_rawTrivialization K i true
  · exact one_rawTrivialization K i true
  · exact one_rawTrivialization K i false

/-- Ordered local-to-global label maps: reciprocal swaps 2/3; one-minus swaps 1/3. -/
def labelPermutation : Fin 3 → Equiv.Perm (Fin 4) :=
  ![Equiv.refl _, Equiv.swap 2 3, Equiv.swap 1 3]

def targetSymmetry : Fin 3 → (SmoothBaseP1.Line K ≅ SmoothBaseP1.Line K) :=
  ![Iso.refl _, P1AffineSymmetries.relativeScalingIso K (BaseRing K)
    (SmoothBaseP1.parameterMap K) (SmoothBaseP1.parameterUnit K),
    P1AffineSymmetries.relativeReflectionIso K (BaseRing K) (SmoothBaseP1.parameterMap K)]

def rawMarks : Fin 4 → (Spec (CommRingCat.of (BaseRing K)) ⟶ SmoothBaseP1.Line K) :=
  ![SmoothBaseP1.linePoint K true 0, SmoothBaseP1.linePoint K false 0,
    SmoothBaseP1.linePoint K false (parameterValue K i), SmoothBaseP1.linePoint K false 1]

abbrev commonPoint := P1AffineSymmetries.point K (BaseRing K) (SmoothBaseP1.parameterMap K)

@[reassoc] theorem targetSymmetry_ground : (targetSymmetry K i).hom ≫
    RelativeP1.toBase K (BaseRing K) (SmoothBaseP1.parameterMap K) =
      RelativeP1.toBase K (BaseRing K) (SmoothBaseP1.parameterMap K) := by
  fin_cases i
  · exact Category.id_comp _
  · exact P1AffineSymmetries.relativeScaling_ground K (BaseRing K)
      (SmoothBaseP1.parameterMap K) (SmoothBaseP1.parameterUnit K)
  · exact P1AffineSymmetries.relativeReflection_ground K (BaseRing K) (SmoothBaseP1.parameterMap K)

/-- All twelve WHOLE P1 section triangles, using the ACTUAL original label permutations. -/
theorem symmetry_marks (j : Fin 4) : rawMarks K i (labelPermutation i j) ≫
    (targetSymmetry K i).hom = SmoothBaseP1.standardMarks K j := by
  fin_cases i
  · fin_cases j <;> exact Category.comp_id _
  · fin_cases j
    · change commonPoint K true 0 ≫
        (P1AffineSymmetries.relativeScalingIso K (BaseRing K) (SmoothBaseP1.parameterMap K)
          (SmoothBaseP1.parameterUnit K)).hom = commonPoint K true 0
      rw [P1AffineSymmetries.relativeScaling_point]
      simp only [ite_true, mul_zero]
    · change commonPoint K false 0 ≫
        (P1AffineSymmetries.relativeScalingIso K (BaseRing K) (SmoothBaseP1.parameterMap K)
          (SmoothBaseP1.parameterUnit K)).hom = commonPoint K false 0
      rw [P1AffineSymmetries.relativeScaling_point]
      simp only [Bool.false_eq_true, ite_false, mul_zero]
    · change commonPoint K false 1 ≫
        (P1AffineSymmetries.relativeScalingIso K (BaseRing K) (SmoothBaseP1.parameterMap K)
          (SmoothBaseP1.parameterUnit K)).hom = commonPoint K false (SmoothBaseP1.parameter K)
      rw [P1AffineSymmetries.relativeScaling_point]
      simp only [Bool.false_eq_true, ite_false, mul_one]
      rw [SmoothBaseP1.parameterUnit_val]
      rfl
    · change commonPoint K false (↑(SmoothBaseP1.parameterUnit K)⁻¹) ≫
        (P1AffineSymmetries.relativeScalingIso K (BaseRing K) (SmoothBaseP1.parameterMap K)
          (SmoothBaseP1.parameterUnit K)).hom = commonPoint K false 1
      rw [P1AffineSymmetries.relativeScaling_point]
      simp only [Bool.false_eq_true, ite_false, Units.mul_inv]
  · fin_cases j
    · exact P1AffineSymmetries.relativeReflection_infinity K (BaseRing K)
        (SmoothBaseP1.parameterMap K)
    · change commonPoint K false 1 ≫
        (P1AffineSymmetries.relativeReflectionIso K (BaseRing K)
          (SmoothBaseP1.parameterMap K)).hom = commonPoint K false 0
      rw [P1AffineSymmetries.relativeReflection_point]
      simp only [sub_self]
    · change commonPoint K false (1 - SmoothBaseP1.parameter K) ≫
        (P1AffineSymmetries.relativeReflectionIso K (BaseRing K)
          (SmoothBaseP1.parameterMap K)).hom = commonPoint K false (SmoothBaseP1.parameter K)
      rw [P1AffineSymmetries.relativeReflection_point]
      congr 1
      ring
    · change commonPoint K false 0 ≫
        (P1AffineSymmetries.relativeReflectionIso K (BaseRing K)
          (SmoothBaseP1.parameterMap K)).hom = commonPoint K false 1
      rw [P1AffineSymmetries.relativeReflection_point]
      simp only [sub_zero]

/-- The three TRUE original conics map to one independently specified P1 over the common M04. -/
def normalization : Curve K i ≅ SmoothBaseP1.Line K :=
  rawTrivialization K i ≪≫ targetSymmetry K i

@[reassoc] theorem normalization_ground : (normalization K i).hom ≫
    RelativeP1.toBase K (BaseRing K) (SmoothBaseP1.parameterMap K) =
      Prestable.familyProjection K (toMarkedBase K i) := by
  rw [normalization, Iso.trans_hom, Category.assoc, targetSymmetry_ground,
    rawTrivialization_ground]

theorem normalization_marks :
    (fun j => Prestable.familyMark K (toMarkedBase K i) (labelPermutation i j) ≫
      (normalization K i).hom) = SmoothBaseP1.standardMarks K := by
  funext j
  change Prestable.familyMark K (toMarkedBase K i) (labelPermutation i j) ≫
    ((rawTrivialization K i).hom ≫ (targetSymmetry K i).hom) = _
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun f => f ≫ (targetSymmetry K i).hom)
      (congrFun (rawTrivialization_marks K i) (labelPermutation i j))).trans (symmetry_marks K i j))

end WP.Geometry.SmoothParameterChanges
