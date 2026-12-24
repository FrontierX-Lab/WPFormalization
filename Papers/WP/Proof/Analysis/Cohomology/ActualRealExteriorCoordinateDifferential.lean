import Papers.WP.Proof.Analysis.Cohomology.ActualRealExteriorCovectorPairing
import Papers.WP.Proof.Analysis.Cohomology.ActualRealModelExteriorLeibniz

/-! The actual real exterior derivative in coordinates, transported into the
original exterior algebra of linear covectors. -/

noncomputable section
set_option autoImplicit false

open scoped BigOperators

namespace WP.Geometry.Cohomology

variable {E : Type} [AddCommGroup E] [Module ℝ E]

/-- Left multiplication by the actual degree-one covector in the exterior algebra. -/
def actualRealExteriorPrepend (ℓ : Module.Dual ℝ E) (n : ℕ) :
    (⋀[ℝ]^n (Module.Dual ℝ E)) →ₗ[ℝ] (⋀[ℝ]^(n + 1) (Module.Dual ℝ E)) :=
  ((LinearMap.mulLeft ℝ (ExteriorAlgebra.ι ℝ ℓ)).comp (Submodule.subtype _)).codRestrict _
    fun a => by
      have hℓ : ExteriorAlgebra.ι ℝ ℓ ∈ ⋀[ℝ]^1 (Module.Dual ℝ E) := by
        simpa only [ExteriorAlgebra.exteriorPower, pow_one] using
          (LinearMap.mem_range_self (ExteriorAlgebra.ι ℝ) ℓ)
      simpa only [LinearMap.comp_apply, LinearMap.mulLeft_apply, Submodule.subtype_apply,
        Nat.add_comm 1 n] using SetLike.mul_mem_graded hℓ a.property

@[simp] theorem actualRealExteriorPrepend_coe {n : ℕ} (ℓ : Module.Dual ℝ E)
    (a : ⋀[ℝ]^n (Module.Dual ℝ E)) :
    (actualRealExteriorPrepend ℓ n a : ExteriorAlgebra ℝ (Module.Dual ℝ E)) =
      ExteriorAlgebra.ι ℝ ℓ * (a : ExteriorAlgebra ℝ (Module.Dual ℝ E)) := rfl

/-- Alternating insertion of a single real covector on the left. -/
def actualRealAlternatingPrepend (ℓ : Module.Dual ℝ E) (n : ℕ) :
    (E [⋀^Fin n]→ₗ[ℝ] ℝ) →ₗ[ℝ] (E [⋀^Fin (n + 1)]→ₗ[ℝ] ℝ) :=
  AlternatingMap.alternatizeUncurryFinLM.comp (LinearMap.smulRightₗ ℓ)

private theorem rawRealPrepend_apply {n : ℕ} (ℓ : Module.Dual ℝ E)
    (a : E [⋀^Fin n]→ₗ[ℝ] ℝ) (v : Fin (n + 1) → E) :
    actualRealAlternatingPrepend ℓ n a v = ∑ i, (-1 : ℝ) ^ i.val * ℓ (v i) * a (i.removeNth v) := by
  simp only [actualRealAlternatingPrepend, LinearMap.comp_apply,
    AlternatingMap.alternatizeUncurryFinLM_apply,
    AlternatingMap.alternatizeUncurryFin_apply, LinearMap.smulRightₗ_apply_apply,
    AlternatingMap.smul_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp [zsmul_eq_mul, smul_eq_mul, mul_assoc]

set_option maxHeartbeats 650000 in
-- Use the true Laplace readout on decomposable covectors, then linear extension.
/-- Reading the original exterior product with one covector is precisely the signed
alternation used by differentiation, in every degree. -/
theorem actualRealExteriorRead_prepend [Module.Finite ℝ E] {n : ℕ}
    (ℓ : Module.Dual ℝ E) (a : ⋀[ℝ]^n (Module.Dual ℝ E)) :
    actualRealExteriorCovectorPairing (n + 1) (actualRealExteriorPrepend ℓ n a) =
      actualRealAlternatingPrepend ℓ n (actualRealExteriorCovectorPairing n a) := by
  have hSpan : a ∈ Submodule.span ℝ (Set.range (exteriorPower.ιMulti ℝ n)) := by
    simp only [exteriorPower.ιMulti_span, Submodule.mem_top]
  induction hSpan using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨f, rfl⟩ := ha
    have hPrepend : actualRealExteriorPrepend ℓ n (exteriorPower.ιMulti ℝ n f) =
        exteriorPower.ιMulti ℝ (n + 1) (Fin.cons ℓ f) := by
      apply Subtype.ext
      simp [ExteriorAlgebra.ιMulti_succ_apply, Matrix.vecTail]
    rw [hPrepend]
    apply AlternatingMap.ext
    intro v
    rw [rawRealPrepend_apply]
    exact actualRealExteriorCovectorPairing_cons ℓ f v
  | zero => simp
  | add _ _ _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | smul _ _ _ h => simp only [map_smul, h]

private theorem rawRealPrepend_continuous {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} (ℓ : F →L[ℝ] ℝ) (a : F [⋀^Fin n]→L[ℝ] ℝ) :
    actualRealAlternatingPrepend ℓ.toLinearMap n a.toAlternatingMap =
      (realModelOneWedge ℓ a).toAlternatingMap := by
  apply AlternatingMap.ext
  intro v
  rw [rawRealPrepend_apply]
  change _ = realModelOneWedge ℓ a v
  rw [realModelOneWedge_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp [zsmul_eq_mul, smul_eq_mul, mul_assoc]

private theorem readPrependContinuous {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Module.Finite ℝ F] {n : ℕ} (ℓ : F →L[ℝ] ℝ) (a : F [⋀^Fin n]→L[ℝ] ℝ) :
    actualRealExteriorCovectorPairing (n + 1)
      (actualRealExteriorPrepend ℓ.toLinearMap n
        ((actualRealExteriorCovectorPairing n).symm a.toAlternatingMap)) =
      (realModelOneWedge ℓ a).toAlternatingMap := by
  rw [actualRealExteriorRead_prepend, LinearEquiv.apply_symm_apply]
  exact rawRealPrepend_continuous ℓ a

private abbrev RealChart (d : ℕ) := Fin d → ℝ
private abbrev RealChartForm (d n : ℕ) := (RealChart d) [⋀^Fin n]→L[ℝ] ℝ

private def coordinateTerm {d n : ℕ} (D : RealChart d →L[ℝ] RealChartForm d n) (i : Fin d) :
    ⋀[ℝ]^(n + 1) (Module.Dual ℝ (RealChart d)) :=
  actualRealExteriorPrepend (LinearMap.proj i) n
    ((actualRealExteriorCovectorPairing n).symm ((D (Pi.single i 1)).toAlternatingMap))

private theorem readCoordinateTerm {d n : ℕ}
    (D : RealChart d →L[ℝ] RealChartForm d n) (i : Fin d) :
    actualRealExteriorCovectorPairing (n + 1) (coordinateTerm D i) =
      (realModelOneWedge (ContinuousLinearMap.proj i) (D (Pi.single i 1))).toAlternatingMap := by
  let ℓ : RealChart d →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hℓ : (LinearMap.proj i : RealChart d →ₗ[ℝ] ℝ) = ℓ.toLinearMap := by
    apply LinearMap.ext
    intro y
    rfl
  have hTerm := readPrependContinuous ℓ (D (Pi.single i 1))
  unfold coordinateTerm
  rw [hℓ]
  exact hTerm

private theorem readCoordinateSum {d n : ℕ} (D : RealChart d →L[ℝ] RealChartForm d n) :
    actualRealExteriorCovectorPairing (n + 1) (∑ i, coordinateTerm D i) =
      (ContinuousAlternatingMap.alternatizeUncurryFin D).toAlternatingMap := by
  let forget : RealChartForm d (n + 1) →ₗ[ℝ]
      ((RealChart d) [⋀^Fin (n + 1)]→ₗ[ℝ] ℝ) := ContinuousAlternatingMap.toAlternatingMapLinear
  let summand : Fin d → RealChartForm d (n + 1) :=
    fun i => realModelOneWedge (ContinuousLinearMap.proj i) (D (Pi.single i 1))
  calc
    _ = ∑ i, actualRealExteriorCovectorPairing (n + 1) (coordinateTerm D i) :=
      _root_.map_sum (actualRealExteriorCovectorPairing (n + 1)) (coordinateTerm D) Finset.univ
    _ = ∑ i, forget (summand i) := Finset.sum_congr rfl (fun i _ => readCoordinateTerm D i)
    _ = forget (∑ i, summand i) := (_root_.map_sum forget summand Finset.univ).symm
    _ = _ := congrArg forget (realModel_alternatize_coordinateExpansion D).symm

/-- The genuine coordinate differential is the sum of exterior multiplications by the
standard coordinate covectors applied to the actual Fréchet component derivatives. -/
theorem actualRealExteriorRead_coordinateDifferential {d n : ℕ}
    (α : (Fin d → ℝ) → (Fin d → ℝ) [⋀^Fin n]→L[ℝ] ℝ) (x : Fin d → ℝ) :
    actualRealExteriorCovectorPairing (E := Fin d → ℝ) (n + 1)
      (∑ i : Fin d, actualRealExteriorPrepend (LinearMap.proj i : (Fin d → ℝ) →ₗ[ℝ] ℝ) n
        ((actualRealExteriorCovectorPairing (E := Fin d → ℝ) n).symm
          ((fderiv ℝ α x (Pi.single i 1)).toAlternatingMap))) =
      (extDeriv α x).toAlternatingMap :=
  readCoordinateSum (fderiv ℝ α x)

end WP.Geometry.Cohomology
