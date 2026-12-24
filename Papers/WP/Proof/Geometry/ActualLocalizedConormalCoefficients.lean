import Papers.WP.Proof.Geometry.ActualMarkedLocalizedDelta
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.Localization.Ideal

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace WP.Geometry.ActualMarkedCoordinates
open SmoothParameterChanges
variable (K : Type) [Field K]

/-- The actual single evaluation kernel on the localized source chart. -/
def sourceIdeal (j : Fin 4) : Ideal (Localized K j) := RingHom.ker (sectionRing K j)
def sourceEquation (j : Fin 4) : Localized K j := localX K j - coefficient K j (safeCoordinate K j)

theorem sourceEquation_mem (j : Fin 4) : sourceEquation K j ∈ sourceIdeal K j := by
  change sectionRing K j (sourceEquation K j) = 0
  simp [sourceEquation]

theorem sourceIdeal_principal (j : Fin 4) : sourceIdeal K j = Ideal.span {sourceEquation K j} := by
  have hc : (sourceIdeal K j).comap (localize K j) =
      RingHom.ker (evalRingHom (safeCoordinate K j)) := by
    rw [sourceIdeal, RingHom.comap_ker, sectionRing_comp]
  calc
    sourceIdeal K j = Ideal.map (localize K j) ((sourceIdeal K j).comap (localize K j)) :=
      (IsLocalization.map_under (Submonoid.powers (denominator K j))
        (Localized K j) (sourceIdeal K j)).symm
    _ = Ideal.span {sourceEquation K j} := by
      rw [hc, ker_evalRingHom, Ideal.map_span, Set.image_singleton]
      congr 2
      exact map_sub (localize K j) _ _

def targetIdeal (i : Fin 3) (j : Fin 4) : Ideal (Polynomial (B K)) :=
  RingHom.ker (evalRingHom (safeCoordinate K (labelPermutation i j)))

def targetEquation (i : Fin 3) (j : Fin 4) : Polynomial (B K) :=
  X - C (safeCoordinate K (labelPermutation i j))

theorem targetEquation_mem (i : Fin 3) (j : Fin 4) :
    targetEquation K i j ∈ targetIdeal K i j := by
  change eval _ (X - C _) = 0
  simp

/-- This is the coordinate-ring arrow of the proved ACTUAL delta chart map. -/
def targetRingMap (i : Fin 3) (j : Fin 4) : Polynomial (B K) →+* Localized K j :=
  eval₂RingHom (coefficient K j) (targetCoordinate K i j)

def reciprocalFactor (j : Fin 4) : Localized K j :=
  if j = 0 ∨ j = 1 then coefficient K j (SmoothBaseP1.parameter K)
  else -((denominatorUnit K j)⁻¹ : (Localized K j)ˣ)

def reflectedFactor (j : Fin 4) : Localized K j :=
  if j = 0 then ((denominatorUnit K j)⁻¹ : (Localized K j)ˣ)
  else if j = 1 then coefficient K j (SmoothBaseP1.parameter K) *
    ((denominatorUnit K j)⁻¹ : (Localized K j)ˣ)
  else if j = 2 then -(coefficient K j (SmoothBaseP1.parameter K) *
    ((oneMinusUnitOn K j)⁻¹ : (Localized K j)ˣ))
  else ((denominatorUnit K j)⁻¹ : (Localized K j)ˣ) *
    ((oneMinusUnitOn K j)⁻¹ : (Localized K j)ˣ)

def factor (i : Fin 3) (j : Fin 4) : Localized K j :=
  ![1, reciprocalFactor K j, reflectedFactor K j] i

theorem targetRingMap_equation (i : Fin 3) (j : Fin 4) :
    targetRingMap K i j (targetEquation K i j) =
      targetCoordinate K i j - coefficient K j (safeCoordinate K (labelPermutation i j)) := by
  rw [targetRingMap, targetEquation, map_sub]
  change eval₂ _ _ X - eval₂ _ _ (C _) = _
  rw [eval₂_X, eval₂_C]

theorem reciprocal_factorization (j : Fin 4) :
    targetRingMap K 1 j (targetEquation K 1 j) = reciprocalFactor K j * sourceEquation K j := by
  rw [targetRingMap_equation]
  fin_cases j
  · change coefficient K 0 (SmoothBaseP1.parameter K) * localX K 0 - coefficient K 0 0 =
      coefficient K 0 (SmoothBaseP1.parameter K) * (localX K 0 - coefficient K 0 0)
    rw [map_zero, sub_zero, sub_zero]
  · change coefficient K 1 (SmoothBaseP1.parameter K) * localX K 1 - coefficient K 1 0 =
      coefficient K 1 (SmoothBaseP1.parameter K) * (localX K 1 - coefficient K 1 0)
    rw [map_zero, sub_zero, sub_zero]
  · change (↑((denominatorUnit K 2)⁻¹) : Localized K 2) - coefficient K 2 1 =
      -(↑((denominatorUnit K 2)⁻¹) : Localized K 2) * (localX K 2 - coefficient K 2 1)
    rw [map_one]
    have h := Units.inv_mul (denominatorUnit K 2)
    have hd : (denominatorUnit K 2 : Localized K 2) = localX K 2 :=
      denominatorUnit_formula K 2
    rw [hd] at h
    linear_combination h
  · change (↑((denominatorUnit K 3)⁻¹) : Localized K 3) - coefficient K 3 1 =
      -(↑((denominatorUnit K 3)⁻¹) : Localized K 3) * (localX K 3 - coefficient K 3 1)
    rw [map_one]
    have h := Units.inv_mul (denominatorUnit K 3)
    have hd : (denominatorUnit K 3 : Localized K 3) = localX K 3 :=
      denominatorUnit_formula K 3
    rw [hd] at h
    linear_combination h

theorem reflected_factorization (j : Fin 4) :
    targetRingMap K 2 j (targetEquation K 2 j) = reflectedFactor K j * sourceEquation K j := by
  rw [targetRingMap_equation]
  fin_cases j
  · change localX K 0 * (↑((denominatorUnit K 0)⁻¹) : Localized K 0) - coefficient K 0 0 =
      (↑((denominatorUnit K 0)⁻¹) : Localized K 0) * (localX K 0 - coefficient K 0 0)
    rw [map_zero]
    ring
  · change (↑((denominatorUnit K 1)⁻¹) : Localized K 1) - coefficient K 1 1 =
      (coefficient K 1 (SmoothBaseP1.parameter K) * (↑((denominatorUnit K 1)⁻¹) : Localized K 1)) *
        (localX K 1 - coefficient K 1 0)
    rw [map_one, map_zero, sub_zero]
    have h := Units.inv_mul (denominatorUnit K 1)
    have hd : (denominatorUnit K 1 : Localized K 1) =
        1 - coefficient K 1 (SmoothBaseP1.parameter K) * localX K 1 :=
      denominatorUnit_formula K 1
    rw [hd] at h
    linear_combination h
  · change ((1 - coefficient K 2 (SmoothBaseP1.parameter K) * localX K 2) *
        (↑((oneMinusUnitOn K 2)⁻¹) : Localized K 2)) - coefficient K 2 1 =
      -(coefficient K 2 (SmoothBaseP1.parameter K) * (↑((oneMinusUnitOn K 2)⁻¹) : Localized K 2)) *
        (localX K 2 - coefficient K 2 1)
    rw [map_one]
    have h := Units.inv_mul (oneMinusUnitOn K 2)
    rw [oneMinusUnitOn_coe] at h
    linear_combination h
  · change ((localX K 3 - 1) * (↑((denominatorUnit K 3)⁻¹) : Localized K 3) *
        (↑((oneMinusUnitOn K 3)⁻¹) : Localized K 3)) - coefficient K 3 0 =
      ((↑((denominatorUnit K 3)⁻¹) : Localized K 3) * (↑((oneMinusUnitOn K 3)⁻¹) : Localized K 3)) *
        (localX K 3 - coefficient K 3 1)
    rw [map_zero, map_one]
    ring

theorem actual_delta_factorization (i : Fin 3) (j : Fin 4) :
    targetRingMap K i j (targetEquation K i j) = factor K i j * sourceEquation K j := by
  fin_cases i
  · rw [targetRingMap_equation]
    change localX K j - coefficient K j (safeCoordinate K j) = 1 * sourceEquation K j
    rw [one_mul]
    rfl
  · exact reciprocal_factorization K j
  · exact reflected_factorization K j

theorem targetRingMap_section (i : Fin 3) (j : Fin 4) :
    (sectionRing K j).comp (targetRingMap K i j) =
      evalRingHom (safeCoordinate K (labelPermutation i j)) := by
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext
    intro r
    change sectionRing K j (eval₂ _ _ (C r)) = eval _ (C r)
    rw [eval₂_C, eval_C, sectionRing_coefficient]
  · have h := congrArg (sectionRing K j) (actual_delta_factorization K i j)
    rw [targetRingMap_equation, map_sub, sectionRing_coefficient, map_mul] at h
    have hz := sourceEquation_mem K j
    change sectionRing K j (sourceEquation K j) = 0 at hz
    rw [hz, mul_zero] at h
    simpa only [RingHom.comp_apply, targetRingMap, coe_eval₂RingHom, eval₂_X,
      coe_evalRingHom, eval_X] using (sub_eq_zero.mp h)

theorem targetIdeal_le_comap (i : Fin 3) (j : Fin 4) :
    targetIdeal K i j ≤ (sourceIdeal K j).comap (targetRingMap K i j) := by
  intro x hx
  change sectionRing K j (targetRingMap K i j x) = 0
  exact (RingHom.congr_fun (targetRingMap_section K i j) x).trans hx

local instance localizedBaseAlgebra (j : Fin 4) : Algebra (B K) (Localized K j) :=
  (coefficient K j).toAlgebra

def targetAlgHom (i : Fin 3) (j : Fin 4) : Polynomial (B K) →ₐ[B K] Localized K j where
  __ := targetRingMap K i j
  commutes' _ := eval₂_C _ _

/-- The actual induced I/I² map for this original single marked-section square. -/
def cotangentMap (i : Fin 3) (j : Fin 4) :
    (targetIdeal K i j).Cotangent →ₗ[B K] (sourceIdeal K j).Cotangent :=
  Ideal.mapCotangent (targetIdeal K i j) (sourceIdeal K j)
    (targetAlgHom K i j) (targetIdeal_le_comap K i j)

theorem cotangentMap_generator (i : Fin 3) (j : Fin 4) :
    cotangentMap K i j ((targetIdeal K i j).toCotangent
      ⟨targetEquation K i j, targetEquation_mem K i j⟩) =
      factor K i j • (sourceIdeal K j).toCotangent
        ⟨sourceEquation K j, sourceEquation_mem K j⟩ := by
  rw [cotangentMap, Ideal.mapCotangent_toCotangent, ← map_smul]
  congr 1
  apply Subtype.ext
  exact actual_delta_factorization K i j

/-- Coefficients reduce along the WHOLE section because its actual kernel annihilates I/I². -/
theorem sourceCotangent_coefficient (j : Fin 4) (a : Localized K j)
    (m : (sourceIdeal K j).Cotangent) : a • m = coefficient K j (sectionRing K j a) • m := by
  have hm : a - coefficient K j (sectionRing K j a) ∈ sourceIdeal K j := by
    change sectionRing K j (a - coefficient K j (sectionRing K j a)) = 0
    rw [map_sub, sectionRing_coefficient, sub_self]
  have h := Ideal.Cotangent.smul_eq_zero_of_mem hm m
  rwa [sub_smul, sub_eq_zero] at h

theorem cotangentMap_first_order (i : Fin 3) (j : Fin 4) :
    cotangentMap K i j ((targetIdeal K i j).toCotangent
      ⟨targetEquation K i j, targetEquation_mem K i j⟩) =
      coefficient K j (sectionRing K j (factor K i j)) • (sourceIdeal K j).toCotangent
        ⟨sourceEquation K j, sourceEquation_mem K j⟩ := by
  rw [cotangentMap_generator, sourceCotangent_coefficient]

theorem denominator_inverse_at_section (j : Fin 4) :
    sectionRing K j ((denominatorUnit K j)⁻¹ : (Localized K j)ˣ) =
      if j = 0 then -1 else 1 := by
  have hd : sectionRing K j (denominatorUnit K j : Localized K j) =
      if j = 0 then -1 else 1 := by
    rw [denominatorUnit_coe]
    exact (RingHom.congr_fun (sectionRing_comp K j) (denominator K j)).trans
      (denominator_evaluation K j)
  have h := congrArg (sectionRing K j) (Units.mul_inv (denominatorUnit K j))
  rw [map_mul, map_one, hd] at h
  split_ifs at h ⊢ with hj
  · linear_combination -h
  · simpa only [one_mul] using h

theorem oneMinus_inverse_at_section (j : Fin 4) :
    sectionRing K j ((oneMinusUnitOn K j)⁻¹ : (Localized K j)ˣ) =
      ((parameterUnit K 2)⁻¹ : (B K)ˣ) := by
  change sectionRing K j
    (↑((Units.map (coefficient K j).toMonoidHom (parameterUnit K 2))⁻¹) : Localized K j) = _
  rw [← map_inv]
  exact sectionRing_coefficient K j _

/-- Evaluations of the computed generator ratios, in the original GLOBAL label order. -/
theorem reciprocal_first_order_table (j : Fin 4) :
    sectionRing K j (reciprocalFactor K j) =
      ![SmoothBaseP1.parameter K, SmoothBaseP1.parameter K, -1, -1] j := by
  fin_cases j
  · exact sectionRing_coefficient K 0 _
  · exact sectionRing_coefficient K 1 _
  · change sectionRing K 2 (-(↑((denominatorUnit K 2)⁻¹) : Localized K 2)) = -1
    rw [map_neg, denominator_inverse_at_section]
    rfl
  · change sectionRing K 3 (-(↑((denominatorUnit K 3)⁻¹) : Localized K 3)) = -1
    rw [map_neg, denominator_inverse_at_section]
    rfl

theorem reflected_first_order_table (j : Fin 4) :
    sectionRing K j (reflectedFactor K j) =
      ![-1, SmoothBaseP1.parameter K,
        -(SmoothBaseP1.parameter K * ((parameterUnit K 2)⁻¹ : (B K)ˣ)),
        ((parameterUnit K 2)⁻¹ : (B K)ˣ)] j := by
  fin_cases j
  · exact denominator_inverse_at_section K 0
  · change sectionRing K 1
      (coefficient K 1 (SmoothBaseP1.parameter K) *
        (↑((denominatorUnit K 1)⁻¹) : Localized K 1)) = _
    rw [map_mul, sectionRing_coefficient, denominator_inverse_at_section]
    exact mul_one _
  · change sectionRing K 2
      (-(coefficient K 2 (SmoothBaseP1.parameter K) *
        (↑((oneMinusUnitOn K 2)⁻¹) : Localized K 2))) = _
    rw [map_neg, map_mul, sectionRing_coefficient, oneMinus_inverse_at_section]
    rfl
  · change sectionRing K 3
      ((↑((denominatorUnit K 3)⁻¹) : Localized K 3) *
        (↑((oneMinusUnitOn K 3)⁻¹) : Localized K 3)) = _
    rw [map_mul, denominator_inverse_at_section, oneMinus_inverse_at_section]
    exact one_mul _

def subOneParameterUnit : (B K)ˣ := (SmoothBaseP1.parameter_sub_one_isUnit K).unit

theorem oneMinus_inverse_subOne :
    (↑((parameterUnit K 2)⁻¹) : B K) = -(↑((subOneParameterUnit K)⁻¹) : B K) := by
  have ha : (parameterUnit K 2 : B K) = 1 - SmoothBaseP1.parameter K :=
    parameterUnit_coe K 2
  have hb : (subOneParameterUnit K : B K) = SmoothBaseP1.parameter K - 1 :=
    (SmoothBaseP1.parameter_sub_one_isUnit K).unit_spec
  have h₁ := Units.mul_inv (parameterUnit K 2)
  have h₂ := Units.mul_inv (subOneParameterUnit K)
  rw [ha] at h₁
  rw [hb] at h₂
  linear_combination -(↑((subOneParameterUnit K)⁻¹) : B K) * h₁ -
    (↑((parameterUnit K 2)⁻¹) : B K) * h₂

/-- The original T/(T-1), -1/(T-1) table, with honest inverses of proven units. -/
theorem reflected_first_order_original_table (j : Fin 4) :
    sectionRing K j (reflectedFactor K j) =
      ![-1, SmoothBaseP1.parameter K,
        SmoothBaseP1.parameter K * (↑((subOneParameterUnit K)⁻¹) : B K),
        -(↑((subOneParameterUnit K)⁻¹) : B K)] j := by
  rw [reflected_first_order_table]
  fin_cases j
  · rfl
  · rfl
  · change -(SmoothBaseP1.parameter K * (↑((parameterUnit K 2)⁻¹) : B K)) =
      SmoothBaseP1.parameter K * (↑((subOneParameterUnit K)⁻¹) : B K)
    rw [oneMinus_inverse_subOne]
    ring
  · exact oneMinus_inverse_subOne K

def computedRatio (i : Fin 3) (j : Fin 4) : B K :=
  ![1, ![SmoothBaseP1.parameter K, SmoothBaseP1.parameter K, -1, -1] j,
    ![-1, SmoothBaseP1.parameter K,
      SmoothBaseP1.parameter K * (↑((subOneParameterUnit K)⁻¹) : B K),
      -(↑((subOneParameterUnit K)⁻¹) : B K)] j] i

theorem factor_at_section (i : Fin 3) (j : Fin 4) :
    sectionRing K j (factor K i j) = computedRatio K i j := by
  fin_cases i
  · exact map_one (sectionRing K j)
  · exact reciprocal_first_order_table K j
  · exact reflected_first_order_original_table K j

/-- An actual induced single-kernel I/I² arrow, whose scalar is now computed rather than assumed. -/
theorem cotangentMap_computed_generator (i : Fin 3) (j : Fin 4) :
    cotangentMap K i j ((targetIdeal K i j).toCotangent
      ⟨targetEquation K i j, targetEquation_mem K i j⟩) =
      coefficient K j (computedRatio K i j) • (sourceIdeal K j).toCotangent
        ⟨sourceEquation K j, sourceEquation_mem K j⟩ := by
  rw [cotangentMap_first_order, factor_at_section]

/-- The coordinate arrow in the coefficient calculation is literally the actual old delta chart. -/
@[reassoc] theorem actual_coordinate_ring_map (i : Fin 3) (j : Fin 4) :
    Spec.map (CommRingCat.ofHom (targetRingMap K i j)) ≫
      curveChart K i (safeChart (labelPermutation i j)) =
        sourceMap K j ≫ (ThreePatchTransitions.transition K 0 i).hom := by
  rw [delta_whole, targetMap, conicProbe, targetRingMap]

@[reassoc] theorem actual_coordinate_ring_to_global (i : Fin 3) (j : Fin 4) :
    Spec.map (CommRingCat.ofHom (targetRingMap K i j)) ≫
      curveChart K i (safeChart (labelPermutation i j)) ≫ toGlobal K i =
        sourceMap K j ≫ toGlobal K 0 := by
  change targetMap K i j ≫ toGlobal K i = _
  exact global_delta_whole K i j

@[reassoc] theorem single_section_whole (i : Fin 3) (j : Fin 4) :
    Spec.map (CommRingCat.ofHom (sectionRing K j)) ≫
      Spec.map (CommRingCat.ofHom (targetRingMap K i j)) =
        Spec.map (CommRingCat.ofHom (evalRingHom (safeCoordinate K (labelPermutation i j)))) := by
  rw [← Spec.map_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (targetRingMap_section K i j)

theorem sourceEquation_ne_zero (j : Fin 4) : sourceEquation K j ≠ 0 := by
  have hi : Function.Injective (localize K j) := IsLocalization.injective (Localized K j)
    (powers_le_nonZeroDivisors_of_noZeroDivisors (denominator_ne_zero K j))
  have he : localize K j (X - C (safeCoordinate K j)) = sourceEquation K j :=
    map_sub (localize K j) _ _
  intro hz
  have hq : X - C (safeCoordinate K j) = 0 := by
    apply hi
    rw [he, hz, map_zero]
  exact (monic_X_sub_C (safeCoordinate K j)).ne_zero hq

def sourceGenerator (j : Fin 4) : (sourceIdeal K j).Cotangent :=
  (sourceIdeal K j).toCotangent ⟨sourceEquation K j, sourceEquation_mem K j⟩

/-- The displayed class is faithful over B; the coefficient formula is not vacuous. -/
theorem sourceGenerator_scalar_zero (j : Fin 4) (b : B K) :
    coefficient K j b • sourceGenerator K j = 0 ↔ b = 0 := by
  constructor
  · intro h
    change coefficient K j b • (sourceIdeal K j).toCotangent _ = 0 at h
    rw [← map_smul] at h
    have hs := ((sourceIdeal K j).toCotangent_eq_zero _).mp h
    change coefficient K j b * sourceEquation K j ∈ sourceIdeal K j ^ 2 at hs
    rw [sourceIdeal_principal, Ideal.span_singleton_pow] at hs
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hs
    have hc : coefficient K j b = sourceEquation K j * r := by
      apply mul_left_cancel₀ (sourceEquation_ne_zero K j)
      change coefficient K j b * sourceEquation K j = sourceEquation K j ^ 2 * r at hr
      calc
        _ = coefficient K j b * sourceEquation K j := mul_comm _ _
        _ = sourceEquation K j ^ 2 * r := hr
        _ = _ := by ring
    have hc' := congrArg (sectionRing K j) hc
    rw [sectionRing_coefficient, map_mul] at hc'
    have hz := sourceEquation_mem K j
    change sectionRing K j (sourceEquation K j) = 0 at hz
    rwa [hz, zero_mul] at hc'
  · rintro rfl
    rw [map_zero, zero_smul]

def sourceCotangentFrame (j : Fin 4) : B K →ₗ[B K] (sourceIdeal K j).Cotangent :=
  LinearMap.toSpanSingleton (B K) _ (sourceGenerator K j)

theorem sourceCotangentFrame_value (j : Fin 4) (b : B K) :
    sourceCotangentFrame K j b = coefficient K j b • sourceGenerator K j := rfl

theorem sourceCotangentFrame_injective (j : Fin 4) :
    Function.Injective (sourceCotangentFrame K j) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro b hb
  exact (sourceGenerator_scalar_zero K j b).mp hb

theorem sourceCotangentFrame_surjective (j : Fin 4) :
    Function.Surjective (sourceCotangentFrame K j) := by
  intro m
  obtain ⟨x, rfl⟩ := (sourceIdeal K j).toCotangent_surjective m
  have hx : x.val ∈ Ideal.span {sourceEquation K j} :=
    (sourceIdeal_principal K j).le x.property
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hx
  refine ⟨sectionRing K j r, ?_⟩
  rw [sourceCotangentFrame_value, ← sourceCotangent_coefficient]
  change r • (sourceIdeal K j).toCotangent _ = _
  rw [← map_smul]
  congr 1
  apply Subtype.ext
  change r * sourceEquation K j = x.val
  rw [hr, mul_comm]

/-- A genuine B-linear frame of the actual SINGLE-section I/I², with its specified generator. -/
def sourceCotangentIso (j : Fin 4) : B K ≃ₗ[B K] (sourceIdeal K j).Cotangent :=
  LinearEquiv.ofBijective (sourceCotangentFrame K j)
    ⟨sourceCotangentFrame_injective K j, sourceCotangentFrame_surjective K j⟩

@[simp] theorem sourceCotangentIso_one (j : Fin 4) :
    sourceCotangentIso K j 1 = sourceGenerator K j := by
  change (1 : B K) • sourceGenerator K j = _
  exact one_smul _ _

end WP.Geometry.ActualMarkedCoordinates
