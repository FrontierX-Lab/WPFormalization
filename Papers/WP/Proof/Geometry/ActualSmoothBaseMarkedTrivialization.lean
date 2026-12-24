import Papers.WP.Proof.Geometry.UnitConicRelativeP1
import Papers.WP.Proof.Geometry.ActualPointedStableConicBaseChange
import Papers.WP.Proof.Geometry.Node.OriginalMarkedIdealSheaf

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.UniversalSmoothing
open scoped WP.Geometry.ProjectiveMarkedSmoothing WP.Geometry.RelativeP1
  WP.AlgebraicGeometry.UniversalSmoothing.BaseChange
namespace WP.Geometry.SmoothBaseP1

variable (K : Type) [Field K]

abbrev BaseRing := Localization.Away (X * (X - 1) : Polynomial K)
def parameterMap : Polynomial K →+* BaseRing K := algebraMap _ _
def parameter : BaseRing K := parameterMap K X

theorem parameter_isUnit : IsUnit (parameter K) :=
  IsLocalization.Away.isUnit_of_dvd (X * (X - 1) : Polynomial K) (dvd_mul_right _ _)

theorem parameter_sub_one_isUnit : IsUnit (parameter K - 1) := by
  change IsUnit (parameterMap K X - 1)
  rw [← map_one (parameterMap K), ← map_sub]
  exact IsLocalization.Away.isUnit_of_dvd (X * (X - 1) : Polynomial K) (dvd_mul_left _ _)

def parameterUnit : (BaseRing K)ˣ := (parameter_isUnit K).unit

theorem parameterUnit_val : (parameterUnit K : BaseRing K) =
    BaseChange.scalarValue K (BaseRing K) (parameterMap K) := (parameter_isUnit K).unit_spec

/-- The literal principal open D(T(T-1)), independently of its affine presentation. -/
def smoothOpen : (Spec (CommRingCat.of (Polynomial K))).Opens :=
  PrimeSpectrum.basicOpen (X * (X - 1))
abbrev SmoothOpen := (smoothOpen K).toScheme

def smoothBaseIso : SmoothOpen K ≅ Spec (CommRingCat.of (BaseRing K)) :=
  basicOpenIsoSpecAway (R := CommRingCat.of (Polynomial K)) (X * (X - 1))

@[reassoc] theorem smoothBaseIso_base : (smoothBaseIso K).hom ≫
    Spec.map (CommRingCat.ofHom (parameterMap K)) =
      (smoothOpen K).ι :=
  basicOpenIsoSpecAway_hom_SpecMap (R := CommRingCat.of (Polynomial K)) _

def markedRingMap : OriginalMarkedCartier.markedBaseRing K →+* BaseRing K :=
  IsLocalization.Away.lift (X - 1 : Polynomial K) (by
    change IsUnit (parameterMap K (X - 1))
    rw [map_sub, map_one]
    exact parameter_sub_one_isUnit K)

theorem markedRingMap_comp : (markedRingMap K).comp
    (algebraMap (Polynomial K) (OriginalMarkedCartier.markedBaseRing K)) = parameterMap K :=
  IsLocalization.Away.lift_comp _ _

def toMarkedBase : Spec (CommRingCat.of (BaseRing K)) ⟶ ProjectiveMarkedSmoothing.OpenBase K :=
  Spec.map (CommRingCat.ofHom (markedRingMap K)) ≫ (OriginalMarkedCartier.markedBaseIso K).inv

@[reassoc] theorem toMarkedBase_original : toMarkedBase K ≫
    ProjectiveMarkedSmoothing.baseEmbedding K =
      Spec.map (CommRingCat.ofHom (parameterMap K)) := by
  rw [toMarkedBase, Category.assoc, OriginalMarkedCartier.markedBaseIso_inv_base,
    ← Spec.map_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (markedRingMap_comp K)

/-- The SAME previously constructed pointed stable family, without replacement of its marks. -/
def pointedFamily := ComponentStability.actualPointedStableFamily K (toMarkedBase K)

abbrev Curve := Prestable.BaseChangedFamily K (toMarkedBase K)
abbrev Line := RelativeP1.Line K (BaseRing K) (parameterMap K)

def originalFibreIso : Curve K ≅ BaseChange.Fibre K (BaseRing K) (parameterMap K) :=
  Prestable.iteratedPullbackIso (ProjectiveSmoothing.structureMorphism K)
    (ProjectiveMarkedSmoothing.baseEmbedding K) (toMarkedBase K) ≪≫
      pullback.congrHom rfl (toMarkedBase_original K)

@[reassoc] theorem originalFibreIso_total : (originalFibreIso K).hom ≫
    BaseChange.toTotal K (BaseRing K) (parameterMap K) =
      Prestable.familyToTotal K (toMarkedBase K) := by
  simp only [originalFibreIso, Iso.trans_hom, Category.assoc, BaseChange.toTotal,
    BaseChange.fieldPoint, pullback.congrHom_hom, pullback.map, pullback.lift_fst, Category.comp_id]
  exact Prestable.iteratedPullbackIso_fst _ _ _

@[reassoc] theorem originalFibreIso_ground : (originalFibreIso K).hom ≫
    BaseChange.structureMorphism K (BaseRing K) (parameterMap K) =
      Prestable.familyProjection K (toMarkedBase K) := by
  simp only [originalFibreIso, Iso.trans_hom, Category.assoc, BaseChange.structureMorphism,
    BaseChange.fieldPoint, pullback.congrHom_hom, pullback.map, pullback.lift_snd, Category.comp_id]
  exact Prestable.iteratedPullbackIso_snd _ _ _

def trivialization : Curve K ≅ Line K := originalFibreIso K ≪≫
  UnitConicP1.conicIso K (BaseRing K) (parameterMap K) (parameterUnit K) (parameterUnit_val K)

@[reassoc] theorem trivialization_ground : (trivialization K).hom ≫
    RelativeP1.toBase K (BaseRing K) (parameterMap K) =
      Prestable.familyProjection K (toMarkedBase K) := by
  rw [trivialization, Iso.trans_hom, Category.assoc, UnitConicP1.conicIso_hom_ground,
    originalFibreIso_ground]

theorem pointedFamily_curve : (pointedFamily K).prestable.curve = Curve K := rfl

theorem pointedFamily_marks : (pointedFamily K).prestable.marks =
    Prestable.familyMark K (toMarkedBase K) := rfl

/-- The existing marked infinity chart is the actual base change of the original chart. -/
@[reassoc] theorem polynomialChart_toOriginal (b : Bool) :
    BaseChange.polynomialChart K (BaseRing K) (parameterMap K) b ≫
        (originalFibreIso K).inv ≫ Prestable.familyToOriginal K (toMarkedBase K) =
      Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (markedRingMap K))) ≫
        OriginalMarkedCartier.markedPolynomialChart K b := by
  apply (cancel_mono (ProjectiveMarkedSmoothing.toTotal K)).mp
  rw [Category.assoc, Category.assoc]
  change BaseChange.polynomialChart K (BaseRing K) (parameterMap K) b ≫
    (originalFibreIso K).inv ≫ Prestable.familyToTotal K (toMarkedBase K) = _
  rw [← originalFibreIso_total, Iso.inv_hom_id_assoc, BaseChange.polynomialChart_total]
  rw [Category.assoc, OriginalMarkedCartier.markedPolynomialChart_total, ← Category.assoc,
    ← Spec.map_comp]
  congr 1
  congr 1
  apply CommRingCat.hom_ext
  change Polynomial.mapRingHom (parameterMap K) =
    (Polynomial.mapRingHom (markedRingMap K)).comp
      (Polynomial.mapRingHom (algebraMap (Polynomial K) (OriginalMarkedCartier.markedBaseRing K)))
  apply RingHom.ext
  intro r
  change Polynomial.map (parameterMap K) r =
    Polynomial.map (markedRingMap K)
      (Polynomial.map (algebraMap (Polynomial K) (OriginalMarkedCartier.markedBaseRing K)) r)
  rw [Polynomial.map_map, markedRingMap_comp]

/-- Evaluation commutes with coefficient base change as an entire scheme morphism. -/
theorem evaluation_baseChange (r : OriginalMarkedCartier.markedBaseRing K) :
    Spec.map (CommRingCat.ofHom (evalRingHom (markedRingMap K r))) ≫
      Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (markedRingMap K))) =
        Spec.map (CommRingCat.ofHom (markedRingMap K)) ≫
          Spec.map (CommRingCat.ofHom (evalRingHom r)) := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext
    intro c
    simp
  · simp

/-- The actual zero and one chart sections, with the ORIGINAL label in each chart. -/
def chartLabel (b d : Bool) : Fin 4 :=
  if d then (if !b then 3 else 2) else (if b then 1 else 0)

@[reassoc] theorem chartPoint_originalMark (b d : Bool) :
    Spec.map (CommRingCat.ofHom (evalRingHom (if d then (1 : BaseRing K) else 0))) ≫
        BaseChange.polynomialChart K (BaseRing K) (parameterMap K) b ≫ (originalFibreIso K).inv =
      Prestable.familyMark K (toMarkedBase K) (chartLabel b d) := by
  apply pullback.hom_ext
  · change (_ ≫ _ ≫ _) ≫ Prestable.familyToOriginal K (toMarkedBase K) =
      Prestable.familyMark K (toMarkedBase K) (chartLabel b d) ≫
        Prestable.familyToOriginal K (toMarkedBase K)
    simp only [Category.assoc]
    rw [polynomialChart_toOriginal, Prestable.familyMark_toOriginal]
    cases d
    · change Spec.map (CommRingCat.ofHom (evalRingHom (0 : BaseRing K))) ≫ _ = _
      rw [← map_zero (markedRingMap K), ← Category.assoc, evaluation_baseChange,
        Category.assoc, OriginalMarkedCartier.markedPolynomialChart_zero]
      rfl
    · change Spec.map (CommRingCat.ofHom (evalRingHom (1 : BaseRing K))) ≫ _ = _
      rw [← map_one (markedRingMap K), ← Category.assoc, evaluation_baseChange,
        Category.assoc, OriginalMarkedCartier.markedPolynomialChart_one]
      rfl
  · change (_ ≫ _ ≫ _) ≫ Prestable.familyProjection K (toMarkedBase K) =
      Prestable.familyMark K (toMarkedBase K) (chartLabel b d) ≫
        Prestable.familyProjection K (toMarkedBase K)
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

/-- Points on the independently defined relative Proj, not transported labels by definition. -/
def linePoint (b : Bool) (r : BaseRing K) : Spec (CommRingCat.of (BaseRing K)) ⟶ Line K :=
  Spec.map (CommRingCat.ofHom (evalRingHom r)) ≫
    RelativeP1.polynomialChart K (BaseRing K) (parameterMap K) b

/-- The full independent ordered target: infinity, zero, the parameter, one. -/
def standardMarks : Fin 4 → (Spec (CommRingCat.of (BaseRing K)) ⟶ Line K) :=
  ![linePoint K true 0, linePoint K false 0, linePoint K false (parameter K), linePoint K false 1]

theorem eval_scale (r : BaseRing K) : Spec.map (CommRingCat.ofHom (evalRingHom r)) ≫
    (UnitConicP1.scaleIso (BaseRing K) (parameterUnit K)).hom =
      Spec.map (CommRingCat.ofHom (evalRingHom ((parameterUnit K : BaseRing K) * r))) := by
  change Spec.map _ ≫ Spec.map
    (CommRingCat.ofHom (UnitConicP1.scale (BaseRing K) (parameterUnit K)).toRingHom) = _
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext
    intro c
    change Polynomial.eval r (UnitConicP1.scale (BaseRing K) (parameterUnit K) (C c)) = _
    have hc : UnitConicP1.scale (BaseRing K) (parameterUnit K) (C c) = C c :=
      (UnitConicP1.scale (BaseRing K) (parameterUnit K)).commutes c
    rw [hc]
    simp
  · change Polynomial.eval r (UnitConicP1.scale (BaseRing K) (parameterUnit K) X) = _
    rw [UnitConicP1.scale_X]
    simp

/-- The two coordinates equal to one describe the SAME scheme-valued point. -/
theorem linePoint_one : linePoint K true 1 = linePoint K false 1 := by
  let e : LaurentPolynomial (BaseRing K) →+* BaseRing K :=
    LaurentPolynomial.eval₂ (RingHom.id _) 1
  have hev (b : Bool) : e.comp (RelativeP1.overlapRingMap (BaseRing K) b) =
      evalRingHom (1 : BaseRing K) := by
    apply Polynomial.ringHom_ext'
    · apply RingHom.ext
      intro r
      change e (RelativeP1.overlapRingMap (BaseRing K) b (C r)) = _
      rw [RelativeP1.overlapRingMap_C]
      exact (LaurentPolynomial.eval₂_C _ _ _).trans (Polynomial.eval_C.symm)
    · change e (RelativeP1.overlapRingMap (BaseRing K) b X) = _
      rw [RelativeP1.overlapRingMap_X]
      cases b <;> simp [e, LaurentPolynomial.eval₂_T]
  have h := congrArg (fun f => Spec.map (CommRingCat.ofHom e) ≫ f)
    (RelativeP1.overlap_square K (BaseRing K) (parameterMap K))
  simp only [← Category.assoc, RelativeP1.overlapMorphism, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, hev] at h
  exact h.symm

/-- The four ORIGINAL whole sections under the whole scheme trivialization. -/
theorem trivialization_marks : (fun i => Prestable.familyMark K (toMarkedBase K) i ≫
    (trivialization K).hom) = standardMarks K := by
  funext i
  fin_cases i
  · change Prestable.familyMark K (toMarkedBase K) (chartLabel false false) ≫ _ = _
    rw [← chartPoint_originalMark K false false]
    simp only [trivialization, Iso.trans_hom, Category.assoc, Iso.inv_hom_id_assoc]
    change Spec.map _ ≫ (BaseChange.polynomialChart K (BaseRing K) (parameterMap K) false ≫
      UnitConicP1.conicToLine K (BaseRing K) (parameterMap K) _ _) = _
    rw [UnitConicP1.polynomialChart_conicToLine]
    rfl
  · change Prestable.familyMark K (toMarkedBase K) (chartLabel true false) ≫ _ = _
    rw [← chartPoint_originalMark K true false]
    simp only [trivialization, Iso.trans_hom, Category.assoc, Iso.inv_hom_id_assoc]
    change Spec.map _ ≫ (BaseChange.polynomialChart K (BaseRing K) (parameterMap K) true ≫
      UnitConicP1.conicToLine K (BaseRing K) (parameterMap K) _ _) = _
    rw [UnitConicP1.polynomialChart_conicToLine]
    change Spec.map _ ≫ (UnitConicP1.scaleIso (BaseRing K) (parameterUnit K)).hom ≫ _ = _
    rw [← Category.assoc, eval_scale]
    simp only [Bool.false_eq_true, ite_false, mul_zero]
    rfl
  · change Prestable.familyMark K (toMarkedBase K) (chartLabel true true) ≫ _ = _
    rw [← chartPoint_originalMark K true true]
    simp only [trivialization, Iso.trans_hom, Category.assoc, Iso.inv_hom_id_assoc]
    change Spec.map _ ≫ (BaseChange.polynomialChart K (BaseRing K) (parameterMap K) true ≫
      UnitConicP1.conicToLine K (BaseRing K) (parameterMap K) _ _) = _
    rw [UnitConicP1.polynomialChart_conicToLine]
    change Spec.map _ ≫ (UnitConicP1.scaleIso (BaseRing K) (parameterUnit K)).hom ≫ _ = _
    rw [← Category.assoc, eval_scale]
    simp only [ite_true, mul_one]
    rw [parameterUnit_val]
    rfl
  · change Prestable.familyMark K (toMarkedBase K) (chartLabel false true) ≫ _ = _
    rw [← chartPoint_originalMark K false true]
    simp only [trivialization, Iso.trans_hom, Category.assoc, Iso.inv_hom_id_assoc]
    change Spec.map _ ≫ (BaseChange.polynomialChart K (BaseRing K) (parameterMap K) false ≫
      UnitConicP1.conicToLine K (BaseRing K) (parameterMap K) _ _) = _
    rw [UnitConicP1.polynomialChart_conicToLine]
    exact linePoint_one K

@[reassoc] theorem standardMarks_ground (i : Fin 4) : standardMarks K i ≫
    RelativeP1.toBase K (BaseRing K) (parameterMap K) = 𝟙 _ := by
  rw [← congrFun (trivialization_marks K) i, Category.assoc, trivialization_ground]
  exact Prestable.familyMark_section K (toMarkedBase K) i

variable {T : Scheme.{0}} (g : T ⟶ Spec (CommRingCat.of (BaseRing K)))

def pullbackTrivialization :
    pullback (Prestable.familyProjection K (toMarkedBase K)) g ≅
      pullback (RelativeP1.toBase K (BaseRing K) (parameterMap K)) g :=
  asIso (pullback.map _ _ _ _ (trivialization K).hom (𝟙 _) (𝟙 _)
    (by rw [Category.comp_id, trivialization_ground]) (by simp only [Category.comp_id,
      Category.id_comp]))

@[reassoc] theorem pullbackTrivialization_fst : (pullbackTrivialization K g).hom ≫
    pullback.fst _ _ = pullback.fst _ _ ≫ (trivialization K).hom :=
  pullback.lift_fst _ _ _

@[reassoc] theorem pullbackTrivialization_snd : (pullbackTrivialization K g).hom ≫
    pullback.snd _ _ = pullback.snd _ _ := by
  change pullback.lift _ _ _ ≫ pullback.snd _ _ = _
  rw [pullback.lift_snd, Category.comp_id]

/-- The P1 target over ANY new scheme is the actual Cartesian pullback of the original Proj. -/
def lineBaseChangeIso :
    pullback (RelativeP1.toBase K (BaseRing K) (parameterMap K)) g ≅
      pullback (NonzeroProjectiveLine.lineStructureMorphism K)
        (g ≫ RelativeP1.basePoint K (BaseRing K) (parameterMap K)) :=
  Prestable.iteratedPullbackIso (NonzeroProjectiveLine.lineStructureMorphism K)
    (RelativeP1.basePoint K (BaseRing K) (parameterMap K)) g

/-- This commutes with the original pointed-family base change on arbitrary schemes. -/
def baseChangedTrivialization : Prestable.BaseChangedFamily K (g ≫ toMarkedBase K) ≅
    pullback (NonzeroProjectiveLine.lineStructureMorphism K)
      (g ≫ RelativeP1.basePoint K (BaseRing K) (parameterMap K)) :=
  (Prestable.iteratedPullbackIso (ProjectiveMarkedSmoothing.structureMorphism K)
    (toMarkedBase K) g).symm ≪≫ pullbackTrivialization K g ≪≫ lineBaseChangeIso K g

@[reassoc] theorem baseChangedTrivialization_ground : (baseChangedTrivialization K g).hom ≫
    pullback.snd _ _ = Prestable.familyProjection K (g ≫ toMarkedBase K) := by
  rw [baseChangedTrivialization, Iso.trans_hom, Iso.trans_hom, Category.assoc, Category.assoc]
  change _ ≫ _ ≫ (Prestable.iteratedPullbackIso _ _ _).hom ≫ pullback.snd _ _ = _
  rw [Prestable.iteratedPullbackIso_snd]
  change (Prestable.iteratedPullbackIso (ProjectiveMarkedSmoothing.structureMorphism K)
    (toMarkedBase K) g).inv ≫ (pullbackTrivialization K g).hom ≫
      pullback.snd (RelativeP1.toBase K (BaseRing K) (parameterMap K)) g = _
  rw [pullbackTrivialization_snd]
  apply (cancel_epi (Prestable.iteratedPullbackIso
    (ProjectiveMarkedSmoothing.structureMorphism K) (toMarkedBase K) g).hom).mp
  rw [Iso.hom_inv_id_assoc]
  exact (Prestable.iteratedPullbackIso_snd _ _ _).symm

/-- Independent target sections are base changes of the already independent P1 points. -/
def baseChangedStandardMark (i : Fin 4) : T ⟶
    pullback (NonzeroProjectiveLine.lineStructureMorphism K)
      (g ≫ RelativeP1.basePoint K (BaseRing K) (parameterMap K)) :=
  pullback.lift (g ≫ standardMarks K i) (𝟙 _) (by
    rw [Category.assoc, standardMarks_ground, Category.comp_id, Category.id_comp]) ≫
      (lineBaseChangeIso K g).hom

theorem baseChangedTrivialization_marks :
    (fun i => Prestable.familyMark K (g ≫ toMarkedBase K) i ≫
      (baseChangedTrivialization K g).hom) = baseChangedStandardMark K g := by
  funext i
  have hm : Prestable.familyMark K (g ≫ toMarkedBase K) i ≫
      (Prestable.iteratedPullbackIso (ProjectiveMarkedSmoothing.structureMorphism K)
        (toMarkedBase K) g).inv =
      pullback.lift (g ≫ Prestable.familyMark K (toMarkedBase K) i) (𝟙 T) (by
        change (g ≫ Prestable.familyMark K (toMarkedBase K) i) ≫
          Prestable.familyProjection K (toMarkedBase K) = (𝟙 T) ≫ g
        rw [Category.assoc, Prestable.familyMark_section, Category.comp_id, Category.id_comp]) := by
    apply (cancel_mono (Prestable.iteratedPullbackIso
      (ProjectiveMarkedSmoothing.structureMorphism K) (toMarkedBase K) g).hom).mp
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact (Prestable.familyMark_composition K (toMarkedBase K) g i).symm
  rw [baseChangedTrivialization, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, ← Category.assoc,
    ← Category.assoc, hm]
  change (_ ≫ (pullbackTrivialization K g).hom) ≫ (lineBaseChangeIso K g).hom =
    _ ≫ (lineBaseChangeIso K g).hom
  congr 1
  apply pullback.hom_ext
  · rw [Category.assoc, pullbackTrivialization_fst, pullback.lift_fst]
    simp only [Prestable.familyProjection]
    rw [pullback.lift_fst_assoc, Category.assoc, congrFun (trivialization_marks K) i]
  · rw [Category.assoc, pullbackTrivialization_snd, pullback.lift_snd]
    simp only [Prestable.familyProjection]
    rw [pullback.lift_snd]

/-- In particular the literal D(T(T-1)) carries the SAME old pointed stable family. -/
def openPointedFamily := ComponentStability.actualPointedStableFamily K
  ((smoothBaseIso K).hom ≫ toMarkedBase K)

def openTrivialization : (openPointedFamily K).prestable.curve ≅
    pullback (NonzeroProjectiveLine.lineStructureMorphism K)
      ((smoothBaseIso K).hom ≫ RelativeP1.basePoint K (BaseRing K) (parameterMap K)) :=
  baseChangedTrivialization K (smoothBaseIso K).hom

@[reassoc] theorem openTrivialization_ground : (openTrivialization K).hom ≫
    pullback.snd _ _ = (openPointedFamily K).prestable.projection :=
  baseChangedTrivialization_ground K (smoothBaseIso K).hom

theorem openTrivialization_marks :
    (fun i => (openPointedFamily K).prestable.marks i ≫ (openTrivialization K).hom) =
      baseChangedStandardMark K (smoothBaseIso K).hom :=
  baseChangedTrivialization_marks K (smoothBaseIso K).hom

end WP.Geometry.SmoothBaseP1
