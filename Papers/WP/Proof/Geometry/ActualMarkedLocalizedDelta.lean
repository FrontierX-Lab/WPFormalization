import Papers.WP.Proof.Geometry.ActualLocalizedMarkedCoordinateFactors

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.UniversalSmoothing
open scoped WP.AlgebraicGeometry.UniversalSmoothing.BaseChange
namespace WP.Geometry.ActualMarkedCoordinates
open MarkedCoordinateFactors SmoothParameterChanges
variable (K : Type) [Field K]

instance base_domain : IsDomain (B K) :=
  IsLocalization.Away.isDomain (B K) (mul_ne_zero X_ne_zero (by
    simpa only [map_one] using (monic_X_sub_C (1 : K)).ne_zero))

def safeChart : Fin 4 → Bool := ![false, true, true, false]
def safeCoordinate : Fin 4 → B K := ![0, 0, 1, 1]

def denominator : Fin 4 → Polynomial (B K) :=
  ![X - 1, 1 - C (SmoothBaseP1.parameter K) * X, X, X]

abbrev Localized (j : Fin 4) := Localization.Away (denominator K j)
def localize (j : Fin 4) : Polynomial (B K) →+* Localized K j := algebraMap _ _
def coefficient (j : Fin 4) : B K →+* Localized K j := (localize K j).comp C
def localX (j : Fin 4) : Localized K j := localize K j X
def denominatorUnit (j : Fin 4) : (Localized K j)ˣ :=
  (IsLocalization.map_units (Localized K j)
    (⟨denominator K j, Submonoid.mem_powers _⟩ : Submonoid.powers (denominator K j))).unit

theorem denominatorUnit_coe (j : Fin 4) : (denominatorUnit K j : Localized K j) =
    localize K j (denominator K j) :=
  (IsLocalization.map_units (Localized K j)
    (⟨denominator K j, Submonoid.mem_powers _⟩ : Submonoid.powers (denominator K j))).unit_spec

theorem denominator_evaluation (j : Fin 4) :
    eval (safeCoordinate K j) (denominator K j) = if j = 0 then -1 else 1 := by
  fin_cases j <;> simp [safeCoordinate, denominator]

theorem denominator_evaluation_unit (j : Fin 4) :
    IsUnit ((evalRingHom (safeCoordinate K j)) (denominator K j)) := by
  rw [show evalRingHom (safeCoordinate K j) (denominator K j) =
    eval (safeCoordinate K j) (denominator K j) from rfl, denominator_evaluation]
  split_ifs <;> simp

theorem denominator_ne_zero (j : Fin 4) : denominator K j ≠ 0 := by
  intro h
  have hu := (denominator_evaluation_unit K j).ne_zero
  apply hu
  rw [h, map_zero]

instance localized_domain (j : Fin 4) : IsDomain (Localized K j) :=
  IsLocalization.Away.isDomain (Localized K j) (denominator_ne_zero K j)

theorem variable_ne_zero (j : Fin 4) : localX K j ≠ 0 := by
  have hi : Function.Injective (localize K j) := IsLocalization.injective (Localized K j)
    (powers_le_nonZeroDivisors_of_noZeroDivisors (denominator_ne_zero K j))
  intro h
  exact X_ne_zero (hi (h.trans (map_zero (localize K j)).symm))

/-- The entire original section factors through the actual principal open. -/
def sectionRing (j : Fin 4) : Localized K j →+* B K :=
  IsLocalization.Away.lift (denominator K j) (denominator_evaluation_unit K j)

theorem sectionRing_comp (j : Fin 4) :
    (sectionRing K j).comp (localize K j) = evalRingHom (safeCoordinate K j) :=
  IsLocalization.Away.lift_comp _ _

@[simp] theorem sectionRing_variable (j : Fin 4) :
    sectionRing K j (localX K j) = safeCoordinate K j := by
  exact (RingHom.congr_fun (sectionRing_comp K j) X).trans (eval_X)

@[simp] theorem sectionRing_coefficient (j : Fin 4) (r : B K) :
    sectionRing K j (coefficient K j r) = r :=
  (RingHom.congr_fun (sectionRing_comp K j) (C r)).trans (eval_C)

def localizationMorphism (j : Fin 4) : Spec (CommRingCat.of (Localized K j)) ⟶
    Spec (CommRingCat.of (Polynomial (B K))) := Spec.map (CommRingCat.ofHom (localize K j))

instance localizationMorphism_open (j : Fin 4) : IsOpenImmersion (localizationMorphism K j) := by
  dsimp only [localizationMorphism, localize]
  infer_instance

theorem localizationMorphism_range (j : Fin 4) : (localizationMorphism K j).opensRange =
    PrimeSpectrum.basicOpen (denominator K j) := by
  change (Spec.map (CommRingCat.ofHom
    (algebraMap (Polynomial (B K)) (Localization.Away (denominator K j))))).opensRange = _
  exact Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of (Polynomial (B K))) _

@[reassoc] theorem whole_section_triangle (j : Fin 4) :
    Spec.map (CommRingCat.ofHom (sectionRing K j)) ≫ localizationMorphism K j =
      Spec.map (CommRingCat.ofHom (evalRingHom (safeCoordinate K j))) := by
  rw [localizationMorphism, ← Spec.map_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (sectionRing_comp K j)

theorem polynomial_universal (j : Fin 4) :
    eval₂RingHom (coefficient K j) (localX K j) = localize K j := by
  apply Polynomial.ringHom_ext'
  · exact RingHom.ext (fun _ => eval₂_C _ _)
  · exact eval₂_X _ _

def sourceMap (j : Fin 4) : Spec (CommRingCat.of (Localized K j)) ⟶ Curve K 0 :=
  conicProbe K (coefficient K j) 0 (safeChart j) (localX K j)

@[reassoc] theorem sourceMap_original_chart (j : Fin 4) :
    sourceMap K j = localizationMorphism K j ≫ curveChart K 0 (safeChart j) := by
  rw [sourceMap, conicProbe, polynomial_universal]
  rfl

def parameterUnitOn (j : Fin 4) : (Localized K j)ˣ :=
  Units.map (coefficient K j).toMonoidHom (SmoothBaseP1.parameterUnit K)
def oneMinusUnitOn (j : Fin 4) : (Localized K j)ˣ :=
  Units.map (coefficient K j).toMonoidHom (parameterUnit K 2)

theorem parameterUnitOn_coe (j : Fin 4) : (parameterUnitOn K j : Localized K j) =
    coefficient K j (SmoothBaseP1.parameter K) := by
  change coefficient K j (SmoothBaseP1.parameterUnit K) = _
  exact congrArg (coefficient K j) (SmoothBaseP1.parameterUnit_val K)

theorem oneMinusUnitOn_coe (j : Fin 4) : (oneMinusUnitOn K j : Localized K j) =
    1 - coefficient K j (SmoothBaseP1.parameter K) := by
  change coefficient K j (parameterUnit K 2) = _
  rw [parameterUnit_coe]
  change coefficient K j (1 - SmoothBaseP1.parameter K) = _
  rw [map_sub, map_one]

def reciprocalCoordinate (j : Fin 4) : Localized K j :=
  if j = 0 ∨ j = 1 then coefficient K j (SmoothBaseP1.parameter K) * localX K j
    else ((denominatorUnit K j)⁻¹ : (Localized K j)ˣ)

def reflectedCoordinate (j : Fin 4) : Localized K j :=
  if j = 0 then localX K j * ((denominatorUnit K j)⁻¹ : (Localized K j)ˣ)
  else if j = 1 then ((denominatorUnit K j)⁻¹ : (Localized K j)ˣ)
  else if j = 2 then
    (1 - coefficient K j (SmoothBaseP1.parameter K) * localX K j) *
      ((oneMinusUnitOn K j)⁻¹ : (Localized K j)ˣ)
  else (localX K j - 1) * ((denominatorUnit K j)⁻¹ : (Localized K j)ˣ) *
    ((oneMinusUnitOn K j)⁻¹ : (Localized K j)ˣ)

def targetCoordinate (i : Fin 3) (j : Fin 4) : Localized K j :=
  ![localX K j, reciprocalCoordinate K j, reflectedCoordinate K j] i

def targetMap (i : Fin 3) (j : Fin 4) : Spec (CommRingCat.of (Localized K j)) ⟶ Curve K i :=
  conicProbe K (coefficient K j) i (safeChart (labelPermutation i j)) (targetCoordinate K i j)

theorem denominatorUnit_formula (j : Fin 4) : (denominatorUnit K j : Localized K j) =
    if j = 0 then localX K j - 1
    else if j = 1 then 1 - coefficient K j (SmoothBaseP1.parameter K) * localX K j
    else localX K j := by
  rw [denominatorUnit_coe]
  fin_cases j
  · change localize K 0 (X - 1) = localize K 0 X - 1
    rw [map_sub, map_one]
  · change localize K 1 (1 - C (SmoothBaseP1.parameter K) * X) =
      1 - localize K 1 (C (SmoothBaseP1.parameter K)) * localize K 1 X
    rw [map_sub, map_one, map_mul]
  · rfl
  · rfl

theorem delta_of_normalized {S : Scheme.{0}} (i : Fin 3) (f : S ⟶ Curve K 0)
    (g : S ⟶ Curve K i)
    (h : f ≫ (normalization K 0).hom = g ≫ (normalization K i).hom) :
    f ≫ (ThreePatchTransitions.transition K 0 i).hom = g := by
  apply (cancel_mono (normalization K i).hom).mp
  simpa only [ThreePatchTransitions.transition, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Iso.inv_hom_id, Category.comp_id] using h

/-- Explicit whole affine coordinate equality on the common normalized P1. -/
def ReciprocalCoordinateEquation (j : Fin 4) : Prop :=
    (if safeChart j then
      commonProbe K (coefficient K j) false
        (coefficient K j (SmoothBaseP1.parameter K) * localX K j)
    else commonProbe K (coefficient K j) true (localX K j)) =
    (if safeChart (labelPermutation 1 j) then
      commonProbe K (coefficient K j) false (reciprocalCoordinate K j)
    else commonProbe K (coefficient K j) true
      (coefficient K j ((SmoothBaseP1.parameterUnit K)⁻¹ : (B K)ˣ) *
        reciprocalCoordinate K j))

theorem reciprocal_coordinate_0 : ReciprocalCoordinateEquation K 0 := by
  change commonProbe K (coefficient K 0) true (localX K 0) =
    commonProbe K (coefficient K 0) true
      (coefficient K 0 ((SmoothBaseP1.parameterUnit K)⁻¹ : (B K)ˣ) *
        (coefficient K 0 (SmoothBaseP1.parameter K) * localX K 0))
  apply congrArg (commonProbe K (coefficient K 0) true)
  have ht : (SmoothBaseP1.parameterUnit K : B K) = SmoothBaseP1.parameter K :=
    (SmoothBaseP1.parameter_isUnit K).unit_spec
  rw [← ht, ← mul_assoc, ← map_mul,
    Units.inv_mul, map_one, one_mul]

theorem reciprocal_coordinate_1 : ReciprocalCoordinateEquation K 1 := by
  unfold ReciprocalCoordinateEquation
  have hs : safeChart (1 : Fin 4) = true := rfl
  have ht : safeChart (labelPermutation 1 (1 : Fin 4)) = true := by decide
  have hr : reciprocalCoordinate K 1 =
      coefficient K 1 (SmoothBaseP1.parameter K) * localX K 1 := by
    unfold reciprocalCoordinate
    split_ifs with h
    · rfl
    · exact (h (Or.inr rfl)).elim
  rw [hs, ht, hr]
  simp only [ite_true]

theorem reciprocal_coordinate_2 : ReciprocalCoordinateEquation K 2 := by
  change commonProbe K (coefficient K 2) false
      (coefficient K 2 (SmoothBaseP1.parameter K) * localX K 2) =
    commonProbe K (coefficient K 2) true
      (coefficient K 2 ((SmoothBaseP1.parameterUnit K)⁻¹ : (B K)ˣ) *
        ((denominatorUnit K 2)⁻¹ : (Localized K 2)ˣ))
  have hd : (denominatorUnit K 2 : Localized K 2) = localX K 2 :=
    denominatorUnit_formula K 2
  dsimp only [commonProbe]
  rw [← hd]
  have ht : (SmoothBaseP1.parameterUnit K : B K) = SmoothBaseP1.parameter K :=
    (SmoothBaseP1.parameter_isUnit K).unit_spec
  rw [← ht]
  exact probe_scaled_overlap K (B K) (SmoothBaseP1.parameterMap K) (coefficient K 2)
    (SmoothBaseP1.parameterUnit K) (denominatorUnit K 2)

theorem reciprocal_coordinate_3 : ReciprocalCoordinateEquation K 3 := by
  change commonProbe K (coefficient K 3) true (localX K 3) =
    commonProbe K (coefficient K 3) false ((denominatorUnit K 3)⁻¹ : (Localized K 3)ˣ)
  have h := probe_overlap K (B K) (SmoothBaseP1.parameterMap K) (coefficient K 3)
    ((denominatorUnit K 3)⁻¹ : (Localized K 3)ˣ)
  simpa only [inv_inv, denominatorUnit_formula, show ¬(3 : Fin 4) = 0 from by decide,
    show ¬(3 : Fin 4) = 1 from by decide, ite_false] using h

theorem reciprocal_normalized_coordinates (j : Fin 4) : ReciprocalCoordinateEquation K j :=
  Fin.cases (reciprocal_coordinate_0 K)
    (Fin.cases (reciprocal_coordinate_1 K)
      (Fin.cases (reciprocal_coordinate_2 K)
        (Fin.cases (reciprocal_coordinate_3 K) (fun i => Fin.elim0 i)))) j

/-- The original reciprocal delta, through its unchanged normalization producer. -/
@[reassoc] theorem reciprocal_delta_whole (j : Fin 4) :
    sourceMap K j ≫ (ThreePatchTransitions.transition K 0 1).hom = targetMap K 1 j := by
  refine delta_of_normalized K 1 (sourceMap K j) (targetMap K 1 j) ?_
  rw [sourceMap, zero_normalization, targetMap, reciprocal_normalization]
  exact reciprocal_normalized_coordinates K j

/-- The original one-minus transition, including the infinity section x = 0. -/
@[reassoc] theorem reflected_delta_whole (j : Fin 4) :
    sourceMap K j ≫ (ThreePatchTransitions.transition K 0 2).hom = targetMap K 2 j := by
  refine delta_of_normalized K 2 (sourceMap K j) (targetMap K 2 j) ?_
  rw [sourceMap, zero_normalization]
  dsimp only [commonProbe]
  fin_cases j
  · change commonProbe K (coefficient K 0) true (localX K 0) =
      conicProbe K (coefficient K 0) 2 false
        (localX K 0 * ((denominatorUnit K 0)⁻¹ : (Localized K 0)ˣ)) ≫
        (normalization K 2).hom
    rw [reflected_infinite_normalization]
    have h := probe_reflection_infinity K (B K) (SmoothBaseP1.parameterMap K)
      (coefficient K 0) (localX K 0) (variable_ne_zero K 0) (denominatorUnit K 0)
      (denominatorUnit_formula K 0)
    dsimp only [commonProbe]
    rw [← h, Category.assoc, reflection_twice, Category.comp_id]
  · change commonProbe K (coefficient K 1) false
        (coefficient K 1 (SmoothBaseP1.parameter K) * localX K 1) =
      conicProbe K (coefficient K 1) 2 false ((denominatorUnit K 1)⁻¹ : (Localized K 1)ˣ) ≫
        (normalization K 2).hom
    rw [reflected_infinite_normalization]
    dsimp only [commonProbe]
    rw [probe_overlap, probe_reflection]
    apply congrArg (commonProbe K (coefficient K 1) false)
    rw [denominatorUnit_formula]
    simp only [show ¬(1 : Fin 4) = 0 from by decide, ite_true, ite_false]
    ring
  · change commonProbe K (coefficient K 2) false
        (coefficient K 2 (SmoothBaseP1.parameter K) * localX K 2) =
      conicProbe K (coefficient K 2) 2 true
        ((1 - coefficient K 2 (SmoothBaseP1.parameter K) * localX K 2) *
          ((oneMinusUnitOn K 2)⁻¹ : (Localized K 2)ˣ)) ≫ (normalization K 2).hom
    rw [reflected_finite_normalization, map_sub, map_one, ← oneMinusUnitOn_coe]
    apply congrArg (commonProbe K (coefficient K 2) false)
    have hb := Units.mul_inv (oneMinusUnitOn K 2)
    linear_combination (1 - coefficient K 2 (SmoothBaseP1.parameter K) * localX K 2) * hb
  · change commonProbe K (coefficient K 3) true (localX K 3) =
      conicProbe K (coefficient K 3) 2 true
        ((localX K 3 - 1) * ((denominatorUnit K 3)⁻¹ : (Localized K 3)ˣ) *
          ((oneMinusUnitOn K 3)⁻¹ : (Localized K 3)ˣ)) ≫
          (normalization K 2).hom
    rw [reflected_finite_normalization, map_sub, map_one, ← oneMinusUnitOn_coe]
    have hd : (denominatorUnit K 3 : Localized K 3) = localX K 3 :=
      denominatorUnit_formula K 3
    have h := probe_overlap K (B K) (SmoothBaseP1.parameterMap K) (coefficient K 3)
      ((denominatorUnit K 3)⁻¹ : (Localized K 3)ˣ)
    simp only [inv_inv, hd] at h
    dsimp only [commonProbe]
    rw [h]
    apply congrArg (commonProbe K (coefficient K 3) false)
    have hb := Units.mul_inv (oneMinusUnitOn K 3)
    have hx := Units.mul_inv (denominatorUnit K 3)
    rw [hd] at hx
    linear_combination ((localX K 3 - 1) * ((denominatorUnit K 3)⁻¹ : (Localized K 3)ˣ)) * hb + hx

@[reassoc] theorem delta_whole (i : Fin 3) (j : Fin 4) :
    sourceMap K j ≫ (ThreePatchTransitions.transition K 0 i).hom = targetMap K i j := by
  fin_cases i
  · change sourceMap K j ≫ (ThreePatchTransitions.transition K 0 0).hom = targetMap K 0 j
    rw [ThreePatchTransitions.transition_self]
    change sourceMap K j ≫ 𝟙 _ = targetMap K 0 j
    rw [Category.comp_id]
    rfl
  · exact reciprocal_delta_whole K j
  · exact reflected_delta_whole K j

instance curveChart_open (i : Fin 3) (b : Bool) : IsOpenImmersion (curveChart K i b) := by
  dsimp only [curveChart]
  infer_instance

instance sourceMap_open (j : Fin 4) : IsOpenImmersion (sourceMap K j) := by
  rw [sourceMap_original_chart]
  infer_instance

@[reassoc] theorem raw_curve_section (i : Fin 3) (j : Fin 4) :
    Spec.map (CommRingCat.ofHom (evalRingHom (safeCoordinate K j))) ≫
      curveChart K i (safeChart j) = Prestable.familyMark K (toMarkedBase K i) j := by
  fin_cases j
  · exact chartPoint_originalMark K i false false
  · exact chartPoint_originalMark K i true false
  · exact chartPoint_originalMark K i true true
  · exact chartPoint_originalMark K i false true

@[reassoc] theorem whole_section_original (j : Fin 4) :
    Spec.map (CommRingCat.ofHom (sectionRing K j)) ≫ sourceMap K j =
      Prestable.familyMark K (toMarkedBase K 0) j := by
  rw [sourceMap_original_chart, whole_section_triangle_assoc, raw_curve_section]

def toGlobal (i : Fin 3) : Curve K i ⟶ GlobalFourMarked.Total K :=
  Prestable.familyToOriginal K (toMarkedBase K i) ≫ GlobalFourMarked.localInclusion K i

/-- The actual localized charts land in the SAME already glued total scheme. -/
@[reassoc] theorem global_delta_whole (i : Fin 3) (j : Fin 4) :
    targetMap K i j ≫ toGlobal K i = sourceMap K j ≫ toGlobal K 0 := by
  rw [← delta_whole K i j]
  simp only [toGlobal, Category.assoc]
  rw [GlobalFourMarked.overlap_transition]

/-- The WHOLE original global section, in its unchanged original label. -/
@[reassoc] theorem whole_section_global (j : Fin 4) :
    Spec.map (CommRingCat.ofHom (sectionRing K j)) ≫ sourceMap K j ≫ toGlobal K 0 =
      ThreePatchBase.commonToLine K ≫ GlobalFourMarked.sectionMap K j := by
  rw [whole_section_original_assoc]
  dsimp only [toGlobal]
  rw [Prestable.familyMark_toOriginal_assoc]
  have h := GlobalFourMarked.sectionMap_original K 0 j
  change ThreePatchBase.openPatch K 0 ≫ GlobalFourMarked.sectionMap K j =
    ProjectiveMarkedSmoothing.mark K j ≫ GlobalFourMarked.localInclusion K 0 at h
  rw [← h, ← Category.assoc, ThreePatchBase.common_triangle]

end WP.Geometry.ActualMarkedCoordinates
