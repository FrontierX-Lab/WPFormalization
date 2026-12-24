import Papers.WP.Proof.Tight.GeometricGeneratingFunctions
import Papers.WP.Proof.Tight.UnmarkedKappaFactor
import Papers.WP.Proof.Coefficients.V5BoundaryGraphCoefficient.ProductEvaluation
import Papers.WP.Proof.Tight.ProtectedCappedClasses
import Papers.WP.Proof.Tight.ZeroFreeBoundaryVolume
import Papers.WP.Proof.Volumes.ClosedVolumePositivity
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCloseGeometry
import Papers.WP.Proof.Volumes.PositiveConvolutionAnalytic
import Papers.WP.Proof.HigherOrder.ShiftedDilaton

/-! Convergence of the protected-boundary series directly from finite WP volume.
This argument works before identification of the protected coefficients. -/

noncomputable section
set_option autoImplicit false
namespace WP
open Set MeasureTheory External V5.Stage1.BoundaryGraph V5.CoefficientsVolume
open Task2.CoefficientsWindows TightUnmarked

variable {P : PsiTheory} {G : WeilPeterssonGeometry P} (T : TightRegions G)

/-- No cycle is tested when no boundary is protected. -/
theorem tightVolume_unmarked (g k : ℕ) (L : Fin 0 → ℝ) :
    tightVolume T g 0 k L (fun _ => 0) = cuspVolume G g (0 + k) := by
  have h : T.region g 0 k L (fun _ => 0) = univ := by
    exact eq_univ_of_forall (fun _ i => Fin.elim0 i)
  have e : Fin.append L (fun _ : Fin k => (0 : ℝ)) = fun _ => 0 := by
    funext i
    refine Fin.addCases (fun j => Fin.elim0 j) (fun j => ?_) i
    simp only [Fin.append_right]
  rw [tightVolume, h, e]
  rfl

/-- The unmarked series is the ordinary cusp series, with its exact physical
denominator for every coefficient. -/
theorem tightGeneratingFunction_unmarked_hasSum (g : ℕ) (hs : Stable g 0)
    (L : Fin 0 → ℝ) (x : ℝ) (hx : x ∈ Ico 0 xCritical) :
    HasSum (fun k : ℕ => tightVolume T g 0 k L (fun _ => 0) /
      ((2 * Real.pi ^ 2) ^ (dimension g 0 + k) * (k.factorial : ℝ)) * x ^ k)
      (markedF P g 0 x) := by
  convert marked_real_hasSum P g 0 x hx using 1
  funext k
  have h : Stable g (0 + k) := by unfold Stable at *; omega
  have hd : dimension g (0 + k) = dimension g 0 + k := by
    unfold dimension
    unfold Stable at hs
    omega
  rw [tightVolume_unmarked, cusp_coefficient_geometric P G _ _ _ h, hd]

theorem tightGeneratingFunction_unmarked_identity (g : ℕ) (hs : Stable g 0)
    (L : Fin 0 → ℝ) (Y : ℝ) (hY : Y ∈ Ico 0 y₀) :
    tightGeneratingFunction T g 0 L (XR Y) = tightShiftedPolynomial P g 0 Y L := by
  have hx : XR Y ∈ Ico (0 : ℝ) xCritical :=
    ⟨XR_nonneg_interior Y hY, XR_strictMonoOn (show Y ∈ Iic y₀ from hY.2.le) (by simp) hY.2⟩
  rw [tightGeneratingFunction, (tightGeneratingFunction_unmarked_hasSum T g hs L _ hx).tsum_eq,
    ← string_flow_proof P g 0 hs Y hY, tightShiftedPolynomial_zero]
  rfl

theorem tightGeneratingFunction_geometric_hasSum (g p : ℕ) (hs : Stable g p)
    (L : Fin p → ℝ) (hL : ∀ i, 0 ≤ L i) (x : ℝ) (hx : x ∈ Ico 0 xCritical) :
    HasSum (fun k : ℕ => tightVolume T g p k L (fun _ => 0) /
      ((2 * Real.pi ^ 2) ^ (dimension g p + k) * (k.factorial : ℝ)) * x ^ k)
      (tightGeneratingFunction T g p L x) := by
  by_cases hp : p = 0
  · subst p
    exact (tightGeneratingFunction_unmarked_hasSum T g hs L x hx).summable.hasSum
  apply Summable.hasSum
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg
    (div_nonneg ENNReal.toReal_nonneg (by positivity)) (pow_nonneg hx.1 _)) ?_
    (single_boundary_hasSum P G g p (by omega) L hL x hx).summable
  intro k
  have h : Stable g (p + k) := by unfold Stable at *; omega
  have hd : dimension g (p + k) = dimension g p + k := by
    unfold dimension
    unfold Stable at hs
    omega
  have hfinite := G.finite_volume g (p + k) _ h (extended_lengths_nonnegative p (p + k) L hL)
  rw [extended_lengths_append] at hfinite
  rw [boundaryCoefficient, ite_eq_left h, hd, extended_lengths_append]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (ENNReal.toReal_mono hfinite (measure_mono (subset_univ _))) (by positivity))
    (pow_nonneg hx.1 _)

end WP

end

/-! The protected series on the joint WP family. Convergence for arbitrary
lengths and the two specializations are independent of the BZ transform. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.TightMoments

open Set MeasureTheory External V5.GenuineChildCut
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
open Cutting

open private initial_tightPolynomial_eq_normalized_boundary
  from Papers.WP.Proof.Tight.ZeroFreeBoundaryVolume

local notation "I₀" => geometricIntersection (actual_boundary_from_three.mpr geometric_higher)
local notation "H₀" => actual_measured_from_three.mpr geometric_higher

def jointTightRegions : TightRegions jointGeometry :=
  Protected.regions I₀ H₀

theorem joint_tight_series_convergence (g p : ℕ) (hs : Stable g p)
    (L : Fin p → ℝ) (hL : ∀ i, 0 ≤ L i) (x : ℝ) (hx : x ∈ Ico 0 xCritical) :
    HasSum (fun k : ℕ => tightVolume jointTightRegions g p k L (fun _ => 0) /
      ((2 * Real.pi ^ 2) ^ (dimension g p + k) * (k.factorial : ℝ)) * x ^ k)
      (tightGeneratingFunction jointTightRegions g p L x) :=
  tightGeneratingFunction_geometric_hasSum jointTightRegions g p hs L hL x hx

theorem joint_unmarked_insertion (g : ℕ) (hs : Stable g 0)
    (L : Fin 0 → ℝ) (Y : ℝ) (hY : Y ∈ Ico 0 y₀) :
    tightGeneratingFunction jointTightRegions g 0 L (XR Y) =
      tightShiftedPolynomial jointTheory g 0 Y L ∧
    tightGeneratingFunction jointTightRegions g 0 L (XR Y) /
      markedF jointTheory g 0 (XR Y) = 1 := by
  have hx : XR Y ∈ Ico (0 : ℝ) xCritical :=
    ⟨XR_nonneg_interior Y hY, XR_strictMonoOn (show Y ∈ Iic y₀ from hY.2.le) (by simp) hY.2⟩
  refine ⟨tightGeneratingFunction_unmarked_identity jointTightRegions g hs L Y hY, ?_⟩
  have hp := V5.Stage1.ShortTight.unmarked_cusp_positive jointTheory g
    (by unfold Stable at hs; omega) (XR Y) hx
  rw [tightGeneratingFunction,
    (tightGeneratingFunction_unmarked_hasSum jointTightRegions g hs L _ hx).tsum_eq,
    div_self hp.ne']

/-- On the unchanged sample space every point passes the protected test if
there is no free boundary. The proof uses injectivity before any integration. -/
theorem joint_unfilled_region (g p : ℕ) (L : Fin p → ℝ) (K : Fin 0 → ℝ) :
    jointTightRegions.region g p 0 L K = univ :=
  Protected.region_unfilled I₀ H₀ g p L K

theorem joint_unfilled_volume (g p : ℕ) (L : Fin p → ℝ) :
    tightVolume jointTightRegions g p 0 L (fun _ => 0) = wpVolume jointGeometry g p L := by
  have he : Fin.append L (fun _ : Fin 0 => (0 : ℝ)) = L := by
    funext i
    simpa using (Fin.append_left L (fun _ : Fin 0 => (0 : ℝ)) i)
  rw [tightVolume, joint_unfilled_region, he]
  rfl

/-- The exact physical normalization at the origin for arbitrary lengths,
including positive labels, follows from the ordinary WP polynomial. -/
theorem joint_tight_insertion_zero (g p : ℕ) (hs : Stable g p)
    (L : Fin p → ℝ) (hL : ∀ i, 0 ≤ L i) :
    tightGeneratingFunction jointTightRegions g p L (XR 0) =
      tightShiftedPolynomial jointTheory g p 0 L := by
  rw [tightGeneratingFunction, XR_zero, tsum_eq_single 0]
  · rw [joint_unfilled_volume, Geometry.wpVolume_eq_boundaryVolumeModel jointTheory
        jointGeometry g p L hs hL, initial_tightPolynomial_eq_normalized_boundary]
    simp only [Nat.add_zero, Nat.factorial_zero, Nat.cast_one, mul_one, pow_zero]
    exact mul_div_cancel_left₀ _ (by positivity)
  · intro k hk
    rw [zero_pow hk, mul_zero]

end WP.TightMoments

end

/-! The ratio H/K satisfies an Euler equation. Its Taylor coefficients
in the second variable have nonnegative parameter jets. -/

noncomputable section
set_option autoImplicit false

namespace WP.TightUnmarked
open Analysis PositiveConvolution Filter Set
open scoped _root_.Topology

private lemma coeff_euler (f : PowerSeries ℂ) (m : ℕ) :
    PowerSeries.coeff m (PowerSeries.X * PowerSeries.derivative f) =
      (m : ℂ) * PowerSeries.coeff m f := by
  cases m with
  | zero => rw [PowerSeries.coeff_zero_eq_constantCoeff]; simp
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    push_cast
    ring

private lemma kernel_euler (Y : ℂ) :
    PowerSeries.C (3 : ℂ) * taylor (H Y) +
      PowerSeries.C (2 : ℂ) * (PowerSeries.X * PowerSeries.derivative (taylor (H Y))) =
        PowerSeries.C (3 : ℂ) * taylor (K Y) := by
  ext n : 1
  rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    coeff_euler, taylor_coeff, taylor_coeff, coeff_H_formula, coeff_K_formula, oddFactorial_succ]
  have hf : (oddFactorial n : ℂ) ≠ 0 := by exact_mod_cast oddFactorial_ne_zero n
  have hn : 2 * (n : ℂ) + 3 ≠ 0 := by
    exact_mod_cast (show 2 * n + 3 ≠ 0 by omega)
  push_cast
  field_simp
  ring

def kernelRatio (Y : ℂ) : PowerSeries ℂ :=
  taylor (H Y) * (taylor (K Y))⁻¹

def kernelRatioCoeff (m : ℕ) (Y : ℂ) : ℂ :=
  PowerSeries.coeff m (kernelRatio Y)

private lemma ratio_euler (Y : ℂ) (ha : deriv X Y ≠ 0) :
    PowerSeries.C (3 : ℂ) * kernelRatio Y +
      PowerSeries.C (2 : ℂ) * (PowerSeries.X * PowerSeries.derivative (kernelRatio Y)) =
    PowerSeries.C (3 : ℂ) + PowerSeries.C (2 : ℂ) * (PowerSeries.X *
      (PowerSeries.derivative (taylor (fun z => Complex.log (deriv X Y / K Y z))) *
        kernelRatio Y)) := by
  have hf : PowerSeries.constantCoeff (taylor (K Y)) ≠ 0 := by simpa [K_zero] using ha
  have hlog := logarithmic_taylor_identity (K Y) ((K_differentiable Y).analyticAt 0)
    (by rw [K_zero]; exact ha)
  simp only [K_zero] at hlog
  have hi : PowerSeries.derivative ((taylor (K Y))⁻¹) =
      PowerSeries.derivative (taylor (fun z => Complex.log (deriv X Y / K Y z))) *
        (taylor (K Y))⁻¹ := by
    rw [PowerSeries.derivative_inv', ← neg_neg (PowerSeries.derivative (taylor (K Y))),
      ← hlog]
    linear_combination
      (PowerSeries.derivative (taylor (fun z => Complex.log (deriv X Y / K Y z))) *
        (taylor (K Y))⁻¹) * PowerSeries.mul_inv_cancel (taylor (K Y)) hf
  have he := congrArg (fun p : PowerSeries ℂ => p * (taylor (K Y))⁻¹) (kernel_euler Y)
  rw [mul_assoc (PowerSeries.C (3 : ℂ)) (taylor (K Y)),
    PowerSeries.mul_inv_cancel _ hf, mul_one] at he
  unfold kernelRatio
  rw [Derivation.leibniz, hi]
  simp only [smul_eq_mul]
  linear_combination he

lemma kernelRatioCoeff_zero (Y : ℂ) (ha : deriv X Y ≠ 0) :
    kernelRatioCoeff 0 Y = 1 := by
  rw [kernelRatioCoeff, kernelRatio, PowerSeries.coeff_zero_eq_constantCoeff,
    map_mul, PowerSeries.constantCoeff_inv]
  simp [H_zero, K_zero, ha]

private def ratioWeight (m i : ℕ) : NNReal :=
  ⟨2 * (i + 1 : ℝ) / (3 + 2 * (m + 1 : ℝ)), by positivity⟩

private lemma ratio_recurrence (Y : ℂ) (ha : deriv X Y ≠ 0) (m : ℕ) :
    kernelRatioCoeff (m + 1) Y =
      ∑ i ∈ Finset.range (m + 1), nnComplexHom (ratioWeight m i) *
        logKCoeff (i + 1) Y * kernelRatioCoeff (m - i) Y := by
  have hc := congrArg (PowerSeries.coeff (m + 1)) (ratio_euler Y ha)
  rw [map_add, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_C_mul, coeff_euler, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
  simp only [PowerSeries.coeff_derivative, taylor_coeff, PowerSeries.coeff_C,
    Nat.succ_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_one, zero_add] at hc
  have hn : 3 + 2 * (m + 1 : ℂ) ≠ 0 := by
    exact_mod_cast (show 3 + 2 * (m + 1) ≠ 0 by omega)
  apply mul_left_cancel₀ hn
  rw [Finset.mul_sum]
  unfold kernelRatioCoeff logKCoeff
  rw [show (3 + 2 * (m + 1 : ℂ)) * PowerSeries.coeff (m + 1) (kernelRatio Y) =
    3 * PowerSeries.coeff (m + 1) (kernelRatio Y) + 2 *
      ((m + 1 : ℂ) * PowerSeries.coeff (m + 1) (kernelRatio Y)) by ring, hc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hw : nnComplexHom (ratioWeight m i) = 2 * (i + 1 : ℂ) / (3 + 2 * (m + 1 : ℂ)) := by
    change Complex.ofReal (2 * (i + 1 : ℝ) / (3 + 2 * (m + 1 : ℝ))) = _
    push_cast
    rfl
  rw [hw]
  field_simp

lemma kernelRatioCoeff_expansion (m : ℕ) (Y : ℂ) (ha : deriv X Y ≠ 0) :
    kernelRatioCoeff m Y = ∑ i ∈ Finset.range (m + 1),
      WP.coeff (H Y) i / deriv X Y * kInverseCoeff (m - i) Y := by
  rw [kernelRatioCoeff, kernelRatio, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← kInverseCoeff_series Y ha, PowerSeries.coeff_C_mul, taylor_coeff]
  field_simp

lemma kernelRatioCoeff_analyticAt (m : ℕ) (Y : ℂ) (ha : deriv X Y ≠ 0) :
    AnalyticAt ℂ (kernelRatioCoeff m) Y := by
  have h := (X_differentiable.analyticAt Y).deriv
  refine AnalyticAt.congr (f := fun W => ∑ i ∈ Finset.range (m + 1),
    WP.coeff (H W) i / deriv X W * kInverseCoeff (m - i) W) ?_ ?_
  · apply Finset.analyticAt_fun_sum
    intro i hi
    exact ((coeff_H_analyticAt i Y).div h ha).mul (kInverseCoeff_analyticAt _ Y ha)
  · filter_upwards [h.continuousAt.eventually_ne ha] with W hW
    exact (kernelRatioCoeff_expansion m W hW).symm

lemma kernelRatioCoeff_positiveJets (m : ℕ) :
    PositiveJets (kernelRatioCoeff m) := by
  have ha : deriv X (0 : ℂ) ≠ 0 := by rw [derivX_zero]; exact one_ne_zero
  have h := ((X_differentiable.analyticAt 0).deriv).continuousAt.eventually_ne ha
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero =>
      have he : kernelRatioCoeff 0 =ᶠ[𝓝 0] fun _ => nnComplexHom 1 := by
        filter_upwards [h] with Y hY
        rw [kernelRatioCoeff_zero Y hY, map_one]
      intro n
      rw [he.iteratedDeriv_eq]
      exact PositiveJets.const 1 n
    | succ m =>
      let f := fun (i : ℕ) (Y : ℂ) =>
        nnComplexHom (ratioWeight m i) * logKCoeff (i + 1) Y * kernelRatioCoeff (m - i) Y
      have he : kernelRatioCoeff (m + 1) =ᶠ[𝓝 0] fun Y => ∑ i ∈ Finset.range (m + 1), f i Y := by
        filter_upwards [h] with Y hY
        exact ratio_recurrence Y hY m
      intro n
      rw [he.iteratedDeriv_eq]
      refine PositiveJets.sum (Finset.range (m + 1)) f ?_ ?_ n
      · intro i hi
        exact (analyticAt_const.mul (logKCoeff_analyticAt (i + 1) 0 ha)).mul
          (kernelRatioCoeff_analyticAt _ 0 ha)
      · intro i hi
        have hp : PositiveJets (logKCoeff (i + 1)) := by
          apply PositiveJets.of_coefficients _ (logKCoeff_parameter_real _)
          intro q
          simpa only [realTaylor_coeff] using K_kernel_parameter_nonneg.1 q i
        have hl := logKCoeff_analyticAt (i + 1) 0 ha
        exact PositiveJets.mul (analyticAt_const.mul hl) (kernelRatioCoeff_analyticAt _ 0 ha)
          (PositiveJets.mul analyticAt_const hl (PositiveJets.const _) hp) (ih _ (by omega))

end WP.TightUnmarked

end

/-! Positive analytic factor for a stable closed amplitude.
The shifted dilaton equation adds a marked point. Inverting the shifted
recursion before summing over its degree produces the ratio H/K. -/

noncomputable section
set_option autoImplicit false
namespace WP.TightUnmarked
open Analysis PositiveConvolution Set Filter
open scoped _root_.Topology

private def dilatonWeight (Y : ℝ) (i : ℕ) : ℝ :=
  (iteratedDeriv (i + 1) X (Y : ℂ)).re / (a Y * oddFactorial (i + 1))

private def realRatio (Y : ℝ) (m : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (m + 1), dilatonWeight Y i * (kInverseCoeff (m - i) Y).re

private lemma kernelRatioCoeff_ofReal (m : ℕ) (Y : ℝ) (hY : Y ∈ Ico 0 y₀) :
    kernelRatioCoeff m (Y : ℂ) = 3 * Complex.ofReal (realRatio Y m) := by
  have ha : deriv X (Y : ℂ) ≠ 0 := by
    rw [derivX_ofReal]
    exact Complex.ofReal_ne_zero.mpr (a_pos Y hY).ne'
  rw [kernelRatioCoeff_expansion m _ ha, derivX_ofReal, realRatio, Complex.ofReal_sum,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hd : iteratedDeriv (i + 1) X (Y : ℂ) =
      Complex.ofReal (iteratedDeriv (i + 1) X (Y : ℂ)).re := by
    apply Complex.ext
    · rfl
    · simpa only [Complex.ofReal_im] using iteratedDeriv_X_im_ofReal (i + 1) Y
  rw [coeff_H_formula, dilatonWeight, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_natCast, ← hd, ← kernel_inverse_ofReal _ Y hY]
  ring

private lemma dilaton_expansion (P : PsiTheory) (g : ℕ) (hs : Stable g 0)
    (Y : ℝ) (hY : Y ∈ Ico 0 y₀) :
    (complexity g 0 : ℝ) * normalized P g [] Y =
      ∑ i ∈ Finset.range (dimension g 0 + 1), ∑ l ∈ Finset.range (dimension g 0 - i + 1),
        dilatonWeight Y i * r Y ^ i * (theta Y l * normalizedChildren P g (i + 1 + l) [] Y) := by
  have hdim : dimension g 1 = dimension g 0 + 1 := by unfold Stable dimension at *; omega
  have hh : 2 ≤ complexity g 1 := by unfold Stable complexity at *; omega
  have hd := shifted_dilaton_proof P g 0 hs Y hY
  simp only [List.replicate_zero, zero_add, hdim] at hd
  rw [hd, Finset.sum_range_succ']
  rw [ite_eq_right (by decide : ¬ 1 ≤ (0 : ℕ)), add_zero]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hdeg : ([i + 1] : List ℕ).sum ≤ dimension g 1 := by
    simp only [List.sum_cons, List.sum_nil, add_zero, hdim]
    omega
  have he : deficit g [i + 1] = dimension g 0 - i := by
    simp [deficit, hdim]
  rw [ite_eq_left (show 1 ≤ i + 1 by omega), Nat.add_sub_cancel,
    normalized_positive_convolution P g (i + 1) [] Y hh hdeg ⟨hY.1, hY.2.le⟩, he, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  unfold dilatonWeight
  simp only [List.map_nil]
  ring

private lemma child_factor (P : PsiTheory) (g : ℕ) (hs : Stable g 0) :
    ∃ B : ℕ → KernelPolynomial, ∀ j ≤ dimension g 0, ∀ Y ∈ Ico 0 y₀,
      normalizedChildren P g (j + 1) [] Y = r Y ^ (dimension g 0 - j) *
        evalKernel (fun l => (kInverseCoeff l Y).re) (B j) := by
  have hh : 2 ≤ complexity g 1 := by unfold Stable complexity at *; omega
  have family (g' : ℕ) (d : List ℤ) :
      ∃ F : KernelPolynomial, 1 ≤ d.length → SignedRepresentation P g' d F := by
    by_cases hd : 1 ≤ d.length
    · obtain ⟨F,hF⟩ := exists_signed_kernel_polynomial P g' d hd
      exact ⟨F, fun _ => hF⟩
    · exact ⟨0, fun h => (hd h).elim⟩
  choose F hF using family
  refine ⟨fun j => childrenPolynomial F g (j + 1) [], ?_⟩
  intro j hj Y hY
  have hb := childrenPolynomial_bihomogeneous P F g (j + 1) _ [] hh rfl
    (fun g' d hd _ => hF g' d hd)
  have he := childrenPolynomial_eval P F g (j + 1) _ [] hh rfl (by simp)
    (fun g' d hd _ => hF g' d hd) Y ⟨hY.1, hY.2.le⟩
  have hdef : signedDeficit g [(↑(j + 1) : ℤ)] = (↑(dimension g 0 - j) : ℤ) := by
    simp only [signedDeficit, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil]
    unfold dimension Stable at *
    omega
  rw [hdef] at hb
  rw [← he, show theta Y = fun l => r Y ^ l * (kInverseCoeff l Y).re from
    funext (theta_rescaled_kInverse Y hY), weighted_eval_scale _ _ hb.2]

private lemma real_unmarked_factor (P : PsiTheory) (g : ℕ) (hs : Stable g 0) :
    ∃ B : ℕ → KernelPolynomial, ∀ Y ∈ Ico 0 y₀,
      (complexity g 0 : ℝ) * (a Y ^ (complexity g 0) * shifted P g [] Y) =
        ∑ j ∈ Finset.range (dimension g 0 + 1), realRatio Y j *
          evalKernel (fun l => (kInverseCoeff l Y).re) (B j) := by
  obtain ⟨B,hB⟩ := child_factor P g hs
  refine ⟨B, ?_⟩
  intro Y hY
  have hd := dilaton_expansion P g hs Y hY
  rw [triangle_sum_reindex] at hd
  rw [normalized, ite_eq_right hY.2.ne] at hd
  simp only [deficit, List.length_nil, List.sum_nil, Nat.sub_zero] at hd
  apply mul_left_cancel₀ (pow_ne_zero (dimension g 0) (r_pos Y hY).ne')
  rw [show r Y ^ (dimension g 0) * ((complexity g 0 : ℝ) *
      (a Y ^ (complexity g 0) * shifted P g [] Y)) =
    (complexity g 0 : ℝ) * (a Y ^ (complexity g 0) * r Y ^ (dimension g 0) *
      shifted P g [] Y) by ring, hd, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ dimension g 0 := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [realRatio, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hpow : r Y ^ i * r Y ^ (j - i) * r Y ^ (dimension g 0 - j) = r Y ^ (dimension g 0) := by
    rw [← pow_add, ← pow_add, Nat.add_sub_of_le hi', Nat.add_sub_of_le hj']
  rw [show i + 1 + (j - i) = j + 1 by omega, hB j hj' Y hY,
    theta_rescaled_kInverse Y hY, ← hpow]
  ring

private def closedFactor (P : PsiTheory) (g : ℕ) (B : ℕ → KernelPolynomial) (z : ℂ) : ℂ :=
  (3 * (complexity g 0 : ℂ))⁻¹ * ∑ j ∈ Finset.range (dimension g 0 + 1),
    kernelRatioCoeff j (planarInverse P z) * regularizedKernelPolynomial P (B j) z

private lemma closedFactor_analyticAt (P : PsiTheory) (g : ℕ) (B : ℕ → KernelPolynomial)
    (z : ℂ) (hz : ‖z‖ < xCritical) :
    AnalyticAt ℂ (closedFactor P g B) z := by
  apply AnalyticAt.mul analyticAt_const
  apply Finset.analyticAt_fun_sum
  intro j hj
  exact ((kernelRatioCoeff_analyticAt _ _ (derivX_planarInverse_ne_zero P z hz)).comp
    (planarInverse_analyticAt P z hz)).mul (regularizedKernelPolynomial_analyticAt P (B j) z hz)

private lemma closedFactor_positiveJets (P : PsiTheory) (g : ℕ) (B : ℕ → KernelPolynomial) :
    PositiveJets (closedFactor P g B) := by
  have hz : ‖(0 : ℂ)‖ < xCritical := by simpa only [norm_zero] using xCritical_pos_parameter
  have ha : deriv X (0 : ℂ) ≠ 0 := by rw [derivX_zero]; exact one_ne_zero
  let u := fun (j : ℕ) (z : ℂ) => kernelRatioCoeff j (planarInverse P z)
  let v := fun (j : ℕ) => regularizedKernelPolynomial P (B j)
  have hu (j : ℕ) : AnalyticAt ℂ (u j) 0 :=
    (kernelRatioCoeff_analyticAt j _ (derivX_planarInverse_ne_zero P 0 hz)).comp
      (planarInverse_analyticAt P 0 hz)
  have hv (j : ℕ) : AnalyticAt ℂ (v j) 0 := regularizedKernelPolynomial_analyticAt P (B j) 0 hz
  have hw (j : ℕ) : AnalyticAt ℂ (fun z => u j z * v j z) 0 := (hu j).mul (hv j)
  have hc : PositiveJets (fun _ : ℂ => (3 * (complexity g 0 : ℂ))⁻¹) := by
    let b : NNReal := ⟨(3 * (complexity g 0 : ℝ))⁻¹, by positivity⟩
    have hb : nnComplexHom b = (3 * (complexity g 0 : ℂ))⁻¹ := by
      change Complex.ofReal (3 * (complexity g 0 : ℝ))⁻¹ = _
      push_cast
      rfl
    rw [← hb]
    exact PositiveJets.const _
  refine PositiveJets.mul analyticAt_const (Finset.analyticAt_fun_sum _ (fun j _ => hw j)) hc ?_
  apply PositiveJets.sum _ (fun j z => u j z * v j z) (fun j _ => hw j)
  intro j hj
  exact PositiveJets.mul (hu j) (hv j)
    (PositiveJets.comp (kernelRatioCoeff_analyticAt j 0 ha) (planarInverse_analyticAt P 0 hz)
      (planarInverse_zero P) (kernelRatioCoeff_positiveJets j) (planarInverse_positiveJets P))
    (regularizedKernelPolynomial_positiveJets P (B j))

private lemma convolutionR_closed_real (P : PsiTheory) (g : ℕ) (hs : Stable g 0)
    (x : ℝ) (hx : x ∈ Ico 0 xCritical) :
    convolutionR P g 0 (x : ℂ) =
      Complex.ofReal (a (inverseY x) ^ (complexity g 0) * shifted P g [] (inverseY x)) := by
  rw [convolutionR, universalV, Phi_iteratedDeriv_ofReal P g 0 hs x hx, List.replicate_zero,
    planarThird_ofReal P x hx, Complex.ofReal_inv, inv_pow, div_inv_eq_mul, mul_comm,
    Complex.ofReal_mul, Complex.ofReal_pow]

private lemma convolutionR_closedFactor (P : PsiTheory) (g : ℕ) (hs : Stable g 0) :
    ∃ B : ℕ → KernelPolynomial,
      EqOn (convolutionR P g 0) (closedFactor P g B) (Metric.ball 0 xCritical) := by
  obtain ⟨B,hB⟩ := real_unmarked_factor P g hs
  refine ⟨B, ?_⟩
  have hf : AnalyticOnNhd ℂ (convolutionR P g 0) (Metric.ball 0 xCritical) := by
    intro z hz
    exact convolutionR_analyticAt_disk P g 0 z
      (by simpa only [Metric.mem_ball, dist_zero_right] using hz)
  have hq : AnalyticOnNhd ℂ (closedFactor P g B) (Metric.ball 0 xCritical) := by
    intro z hz
    exact closedFactor_analyticAt P g B z
      (by simpa only [Metric.mem_ball, dist_zero_right] using hz)
  have hc : xCritical / 2 ∈ Ioo 0 xCritical :=
    ⟨half_pos xCritical_pos_parameter, half_lt_self xCritical_pos_parameter⟩
  have hm : ((xCritical / 2 : ℝ) : ℂ) ∈ Metric.ball 0 xCritical := by
    simpa only [Metric.mem_ball, dist_zero_right, Complex.norm_of_nonneg hc.1.le] using hc.2
  apply complex_identity_of_real_germ _ _ _ (xCritical / 2) hf hq
    (convex_ball (0 : ℂ) xCritical).isPreconnected hm
  filter_upwards [isOpen_Ioo.mem_nhds hc] with x hx
  have hx' : x ∈ Ico 0 xCritical := ⟨hx.1.le, hx.2⟩
  have hy := (inverseY_branch x hx').1
  have hn : (complexity g 0 : ℂ) ≠ 0 := by
    exact_mod_cast (show complexity g 0 ≠ 0 by unfold Stable complexity at *; omega)
  have he (j : ℕ) : regularizedKernelPolynomial P (B j) (x : ℂ) =
      Complex.ofReal (evalKernel (fun l => (kInverseCoeff l (inverseY x)).re) (B j)) := by
    unfold regularizedKernelPolynomial
    rw [planarInverse_ofReal P x hx']
    have hv : (fun l => kInverseCoeff l (inverseY x)) =
        fun l => Complex.ofReal (kInverseCoeff l (inverseY x)).re := by
      funext l
      exact kernel_inverse_ofReal l _ hy
    rw [hv, polynomial_eval_ofReal]
  rw [convolutionR_closed_real P g hs x hx', closedFactor]
  apply mul_left_cancel₀ (show 3 * (complexity g 0 : ℂ) ≠ 0 by exact mul_ne_zero (by norm_num) hn)
  rw [mul_inv_cancel_left₀ (mul_ne_zero (by norm_num) hn), mul_assoc,
    ← Complex.ofReal_natCast, ← Complex.ofReal_mul, hB _ hy, Complex.ofReal_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [planarInverse_ofReal P x hx', kernelRatioCoeff_ofReal j _ hy, he,
    Complex.ofReal_mul, mul_assoc]

/-- The stable unmarked quotient has real, nonnegative Taylor coefficients.
No input about higher kappa intersections is required. -/
theorem unmarked_convolution_positiveJets (P : PsiTheory) (g : ℕ) (hs : Stable g 0) :
    PositiveJets (convolutionR P g 0) := by
  obtain ⟨B,hB⟩ := convolutionR_closedFactor P g hs
  have he : convolutionR P g 0 =ᶠ[𝓝 (0 : ℂ)] closedFactor P g B := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) xCritical_pos_parameter] with z hz
    exact hB hz
  intro n
  rw [he.iteratedDeriv_eq]
  exact closedFactor_positiveJets P g B n

theorem convolutionR_allStable_positiveJets (P : PsiTheory) (g p : ℕ) (hs : Stable g p) :
    PositiveJets (convolutionR P g p) := by
  by_cases hp : p = 0
  · subst p
    exact unmarked_convolution_positiveJets P g hs
  · exact convolutionR_positiveJets P g p (by omega) hs

end WP.TightUnmarked

end

/-! Positive analytic factor and profile for all stable shifted insertions,
including the unmarked physical generating function. -/

noncomputable section
set_option autoImplicit false
namespace WP.TightUnmarked

open Set PositiveConvolution External TightMoments

def stableFactor (P : PsiTheory) (g p : ℕ) (L : Fin p → ℝ) (z : ℂ) : ℂ :=
  if p = 0 then convolutionR P g 0 z else TightConvolution.tightR P g p L z

theorem stableFactor_analyticAt (P : PsiTheory) (g p : ℕ) (L : Fin p → ℝ)
    (z : ℂ) (hz : ‖z‖ < xCritical) :
    AnalyticAt ℂ (stableFactor P g p L) z := by
  unfold stableFactor
  split_ifs
  · exact convolutionR_analyticAt_disk P g 0 z hz
  · exact TightConvolution.tightR_analyticAt P g p L z hz

theorem stableFactor_real_nonnegative_coefficients (P : PsiTheory) (g p : ℕ)
    (hs : Stable g p) (L : Fin p → ℝ) :
    ∀ j, 0 ≤ realCoeff (stableFactor P g p L) j ∧
      (WP.coeff (stableFactor P g p L) j).im = 0 := by
  unfold stableFactor
  split_ifs with hp
  · subst p
    exact (unmarked_convolution_positiveJets P g hs).coefficient_nonneg
  · exact TightConvolution.tightR_real_nonnegative_coefficients P g p L

theorem stableFactor_taylor (P : PsiTheory) (g p : ℕ) (L : Fin p → ℝ)
    (z : ℂ) (hz : ‖z‖ < xCritical) :
    HasSum (fun j => WP.coeff (stableFactor P g p L) j * z ^ j) (stableFactor P g p L z) :=
  analytic_ball_hasSum _ xCritical Analysis.xCritical_pos_parameter
    (stableFactor_analyticAt P g p L) z hz

theorem unmarked_positive_factor (P : PsiTheory) (g : ℕ) (z : ℂ) (hz : ‖z‖ < xCritical) :
    Phi P g z = universalV P z ^ (complexity g 0) * convolutionR P g 0 z := by
  have hv : universalV P z ≠ 0 := planar_third_ne_zero P z hz
  rw [convolutionR, iteratedDeriv_zero, mul_div_cancel₀ _ (pow_ne_zero _ hv)]

theorem shifted_stable_factor (P : PsiTheory) (g p : ℕ) (hs : Stable g p)
    (L : Fin p → ℝ) (x : ℝ) (hx : x ∈ Ico 0 xCritical) :
    Complex.ofReal (tightShiftedPolynomial P g p (inverseY x) L) =
      universalV P (x : ℂ) ^ (complexity g p) * stableFactor P g p L (x : ℂ) := by
  have hz : ‖(x : ℂ)‖ < xCritical := by rw [Complex.norm_of_nonneg hx.1]; exact hx.2
  unfold stableFactor
  split_ifs with hp
  · subst p
    rw [tightShiftedPolynomial_zero, ← unmarked_positive_factor P g _ hz]
    simpa only [List.replicate_zero, iteratedDeriv_zero] using
      (Phi_iteratedDeriv_ofReal P g 0 hs x hx).symm
  · rw [← momentTightG_ofReal P g p L x hx]
    exact momentTightG_eq_positive_factor P g p (by omega) hs L _ hz

theorem shifted_stable_bounds (P : PsiTheory) (g p : ℕ) (hs : Stable g p)
    (Y : ℝ) (hY : Y ∈ Ico 0 y₀) (L : Fin p → ℝ) :
    1 ≤ tightShiftedPolynomial P g p Y L / markedF P g p (XR Y) ∧
    tightShiftedPolynomial P g p Y L / markedF P g p (XR Y) ≤
      ∏ i, boundaryFactor 0 (tightParameterScale Y * L i) := by
  by_cases hp : p = 0
  · subst p
    have hx : XR Y ∈ Ico (0 : ℝ) xCritical :=
      ⟨XR_nonneg_interior Y hY, XR_strictMonoOn (show Y ∈ Iic y₀ from hY.2.le) (by simp) hY.2⟩
    have hn := V5.Stage1.ShortTight.unmarked_cusp_positive P g
      (by unfold Stable at hs; omega) _ hx
    have he := string_flow_proof P g 0 hs Y hY
    rw [List.replicate_zero] at he
    simp [tightShiftedPolynomial_zero, he, hn.ne']
  · rw [← string_flow_proof P g p hs Y hY]
    exact tightShiftedPolynomial_bounds P g p (by omega) hs Y hY L

theorem shifted_stable_uniform_relative_error (P : PsiTheory) (p : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : ℕ, 1 ≤ g → Stable g p → ∀ Y ∈ Ico 0 y₀, ∀ L : Fin p → ℝ,
      (∀ i, 0 ≤ L i) → (∀ i, tightParameterScale Y * L i ≤ B) →
      |tightShiftedPolynomial P g p Y L / (markedF P g p (XR Y) *
        ∏ i, boundaryFactor 0 (tightParameterScale Y * L i)) - 1| ≤ C / (g : ℝ) := by
  by_cases hp : p = 0
  · subst p
    refine ⟨1, one_pos, ?_⟩
    intro g hg hs Y hY L hL hb
    have h := shifted_stable_bounds P g 0 hs Y hY L
    simp only [Finset.univ_eq_empty, Finset.prod_empty] at h ⊢
    rw [mul_one, le_antisymm h.2 h.1, sub_self, abs_zero]
    positivity
  · obtain ⟨C,hC,he⟩ := tightShiftedPolynomial_uniform_relative_error P p (by omega) B hB
    refine ⟨C, hC, ?_⟩
    intro g hg hs Y hY L hL hb
    rw [← string_flow_proof P g p hs Y hY]
    exact he g hg Y hY L hL hb

theorem unmarked_physical_positive_factor {P : PsiTheory} {G : WeilPeterssonGeometry P}
    (T : TightRegions G) (g : ℕ) (hs : Stable g 0) (L : Fin 0 → ℝ)
    (x : ℝ) (hx : x ∈ Ico 0 xCritical) :
    Complex.ofReal (tightGeneratingFunction T g 0 L x) =
      universalV P (x : ℂ) ^ (complexity g 0) * stableFactor P g 0 L (x : ℂ) := by
  have hy := inverseY_branch x hx
  have he := tightGeneratingFunction_unmarked_identity T g hs L _ hy.1
  rw [hy.2] at he
  rw [he]
  exact shifted_stable_factor P g 0 hs L x hx

end WP.TightUnmarked

end

/-! At protected cusps tightness is vacuous on the original WP quotient.
The true geometric generating function then has the full stable profile,
nonnegative factor and exact shifted insertion at every subcritical point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.TightMoments

open Set MeasureTheory External V5.GenuineChildCut TightUnmarked
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
open V5.Stage1.BoundaryGraph V5.CoefficientsVolume Task2.CoefficientsWindows

theorem joint_protected_cusps (g p k : ℕ) (hs : Stable g p) (K : Fin k → ℝ) :
    jointTightRegions.region g p k 0 K = univ := by
  apply eq_univ_of_forall
  intro X i c he hc
  let h := wpSlice_admissible X
  exact Protected.zero_protected_unique (actualWPPeripheral g (p + k) h.1)
    (actualWPPeripheral g p hs) (actualWPPants g (p + k) h.1) (actualWPPants g p hs) h.2
    (Protected.marking g (p + k) (Fin.append 0 K) X) i c he hc

theorem joint_cusp_volume (g p k : ℕ) (hs : Stable g p) :
    tightVolume jointTightRegions g p k 0 (fun _ => 0) = cuspVolume jointGeometry g (p + k) := by
  have he : Fin.append (0 : Fin p → ℝ) (fun _ : Fin k => (0 : ℝ)) = fun _ => 0 := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left, Pi.zero_apply]
    · simp only [Fin.append_right]
  rw [tightVolume, joint_protected_cusps g p k hs, he]
  rfl

theorem joint_cusp_identity (g p : ℕ) (hs : Stable g p)
    (x : ℝ) (hx : x ∈ Ico 0 xCritical) :
    tightGeneratingFunction jointTightRegions g p 0 x = markedF jointTheory g p x := by
  rw [tightGeneratingFunction, ← (marked_real_hasSum jointTheory g p x hx).tsum_eq]
  apply tsum_congr
  intro k
  have h : Stable g (p + k) := by unfold Stable at *; omega
  have hd : dimension g (p + k) = dimension g p + k := by
    unfold dimension Stable at *
    omega
  rw [joint_cusp_volume g p k hs, cusp_coefficient_geometric jointTheory jointGeometry _ _ _ h, hd]

theorem tightShiftedPolynomial_cusps (P : PsiTheory) (g p : ℕ) (Y : ℝ) :
    tightShiftedPolynomial P g p Y 0 = shifted P g (List.replicate p 0) Y := by
  unfold tightShiftedPolynomial
  have hm : (0 : Fin p → ℕ) ∈ degreeTuples g p := by rw [mem_degreeTuples_iff]; simp
  rw [Finset.sum_eq_single (0 : Fin p → ℕ)]
  · have he : List.ofFn (0 : Fin p → ℕ) = List.replicate p 0 := by
      change List.ofFn (fun _ : Fin p => (0 : ℕ)) = _
      exact List.ofFn_const p 0
    simp [he]
  · intro d hd hn
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    have hi' : 2 * d i ≠ 0 := Nat.mul_ne_zero (by decide) hi
    rw [Finset.prod_eq_zero (Finset.mem_univ i)
      (by rw [Pi.zero_apply, zero_pow hi', zero_div]), mul_zero]
  · exact fun h => (h hm).elim

theorem joint_cusp_insertion (g p : ℕ) (hs : Stable g p)
    (Y : ℝ) (hY : Y ∈ Ico 0 y₀) :
    tightGeneratingFunction jointTightRegions g p 0 (XR Y) =
      tightShiftedPolynomial jointTheory g p Y 0 := by
  have hx : XR Y ∈ Ico (0 : ℝ) xCritical :=
    ⟨XR_nonneg_interior Y hY, XR_strictMonoOn (show Y ∈ Iic y₀ from hY.2.le) (by simp) hY.2⟩
  rw [joint_cusp_identity g p hs _ hx, tightShiftedPolynomial_cusps,
    string_flow_proof _ _ _ hs Y hY]

theorem joint_cusp_factor (g p : ℕ) (hs : Stable g p)
    (x : ℝ) (hx : x ∈ Ico 0 xCritical) :
    Complex.ofReal (tightGeneratingFunction jointTightRegions g p 0 x) =
      universalV jointTheory (x : ℂ) ^ (complexity g p) *
        stableFactor jointTheory g p 0 (x : ℂ) := by
  have hy := inverseY_branch x hx
  have he := joint_cusp_insertion g p hs _ hy.1
  rw [hy.2] at he
  rw [he]
  exact shifted_stable_factor jointTheory g p hs 0 x hx

end WP.TightMoments

end

/-! Coefficient comparison on the physical slices, including arbitrary
numbers of protected cusps and the initial coefficient at every length.
Only coefficients with a free cusp and a positive protected length can
contribute to the difference of the two series. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.TightMoments

open Set Filter MeasureTheory External TightUnmarked PositiveConvolution
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
open V5.Stage1.BoundaryGraph V5.CoefficientsVolume Task2.CoefficientsWindows
open scoped _root_.Topology

lemma momentTightG_cusps (P : PsiTheory) (g p : ℕ) (hs : Stable g p) :
    EqOn (momentTightG P g p 0) (iteratedDeriv p (Phi P g)) (Metric.ball 0 xCritical) := by
  have hf : AnalyticOnNhd ℂ (momentTightG P g p 0) (Metric.ball 0 xCritical) := by
    intro z hz
    exact momentTightG_analyticAt P g p 0 z
      (by simpa only [Metric.mem_ball, dist_zero_right] using hz)
  have hq : AnalyticOnNhd ℂ (iteratedDeriv p (Phi P g)) (Metric.ball 0 xCritical) := by
    intro z hz
    have hz' : ‖z‖ < xCritical := by simpa only [Metric.mem_ball, dist_zero_right] using hz
    simpa only [iteratedDeriv_eq_iterate] using
      (Phi_analyticAt_open_disk P g z hz').iterated_deriv p
  have hc : xCritical / 2 ∈ Ioo 0 xCritical :=
    ⟨half_pos Analysis.xCritical_pos_parameter, half_lt_self Analysis.xCritical_pos_parameter⟩
  have hm : ((xCritical / 2 : ℝ) : ℂ) ∈ Metric.ball 0 xCritical := by
    simpa only [Metric.mem_ball, dist_zero_right, Complex.norm_of_nonneg hc.1.le] using hc.2
  apply Analysis.complex_identity_of_real_germ _ _ _ (xCritical / 2) hf hq
    (convex_ball (0 : ℂ) xCritical).isPreconnected hm
  filter_upwards [isOpen_Ioo.mem_nhds hc] with x hx
  have hx' : x ∈ Ico 0 xCritical := ⟨hx.1.le, hx.2⟩
  rw [momentTightG_ofReal P g p 0 x hx', tightShiftedPolynomial_cusps,
    Phi_iteratedDeriv_ofReal P g p hs x hx']

theorem joint_normalized_cusp_coefficient (g p k : ℕ) (hs : Stable g p) :
    tightVolume jointTightRegions g p k 0 (fun _ => 0) /
      ((2 * Real.pi ^ 2) ^ (dimension g p + k) * (k.factorial : ℝ)) =
      realCoeff (momentTightG jointTheory g p 0) k := by
  have he : momentTightG jointTheory g p 0 =ᶠ[𝓝 0] iteratedDeriv p (Phi jointTheory g) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) Analysis.xCritical_pos_parameter] with z hz
    exact momentTightG_cusps jointTheory g p hs hz
  have h : Stable g (p + k) := by unfold Stable at *; omega
  have hd : dimension g (p + k) = dimension g p + k := by unfold dimension Stable at *; omega
  have hv := cusp_coefficient_geometric jointTheory jointGeometry g p k h
  rw [hd] at hv
  rw [joint_cusp_volume g p k hs, ← hv, realCoeff, realCoeff, WP.coeff, WP.coeff,
    he.iteratedDeriv_eq]

theorem joint_initial_coefficient (g p : ℕ) (hs : Stable g p)
    (L : Fin p → ℝ) (hL : ∀ i, 0 ≤ L i) :
    tightVolume jointTightRegions g p 0 L (fun _ => 0) /
      ((2 * Real.pi ^ 2) ^ (dimension g p + 0) * ((0 : ℕ).factorial : ℝ)) =
      realCoeff (momentTightG jointTheory g p L) 0 := by
  have ht := joint_tight_insertion_zero g p hs L hL
  rw [tightGeneratingFunction, XR_zero, tsum_eq_single 0] at ht
  · have hx : (0 : ℝ) ∈ Ico 0 xCritical := ⟨le_rfl, Analysis.xCritical_pos_parameter⟩
    have he := momentTightG_ofReal jointTheory g p L 0 hx
    rw [Analysis.inverseY_zero_value, Complex.ofReal_zero] at he
    rw [pow_zero, mul_one] at ht
    simpa only [realCoeff, WP.coeff, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, he, Complex.ofReal_re] using ht
  · intro k hk
    rw [zero_pow hk, mul_zero]

theorem joint_coefficient_difference (g p : ℕ) (hs : Stable g p)
    (L : Fin p → ℝ) (hL : ∀ i, 0 ≤ L i) (x : ℝ) (hx : x ∈ Ico 0 xCritical) :
    HasSum (fun k : ℕ =>
      (tightVolume jointTightRegions g p k L (fun _ => 0) /
        ((2 * Real.pi ^ 2) ^ (dimension g p + k) * (k.factorial : ℝ)) -
          realCoeff (momentTightG jointTheory g p L) k) * x ^ k)
      (tightGeneratingFunction jointTightRegions g p L x -
        tightShiftedPolynomial jointTheory g p (inverseY x) L) := by
  have hz : ‖(x : ℂ)‖ < xCritical := by rw [Complex.norm_of_nonneg hx.1]; exact hx.2
  have hm : HasSum (fun k => realCoeff (momentTightG jointTheory g p L) k * x ^ k)
      (tightShiftedPolynomial jointTheory g p (inverseY x) L) := by
    have ht := (momentTightG_taylor jointTheory g p L (x : ℂ) hz).mapL Complex.reCLM
    convert ht using 1
    · ext k
      simp only [Complex.reCLM_apply, ← Complex.ofReal_pow, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, realCoeff]
    · rw [momentTightG_ofReal jointTheory g p L x hx]
      rfl
  simpa only [sub_mul] using (joint_tight_series_convergence g p hs L hL x hx).sub hm

/-- Reduction to the remaining geometric coefficients. Only the positive
degree and nonzero nonnegative length case enters the premise. -/
theorem joint_insertion_of_nonzero_coefficients (g p : ℕ) (hs : Stable g p)
    (L : Fin p → ℝ) (hL : ∀ i, 0 ≤ L i)
    (h : (∃ i, 0 < L i) → ∀ k : ℕ, 0 < k →
      tightVolume jointTightRegions g p k L (fun _ => 0) /
        ((2 * Real.pi ^ 2) ^ (dimension g p + k) * (k.factorial : ℝ)) =
          realCoeff (momentTightG jointTheory g p L) k)
    (Y : ℝ) (hY : Y ∈ Ico 0 y₀) :
    tightGeneratingFunction jointTightRegions g p L (XR Y) =
      tightShiftedPolynomial jointTheory g p Y L := by
  have hx : XR Y ∈ Ico (0 : ℝ) xCritical :=
    ⟨XR_nonneg_interior Y hY, XR_strictMonoOn (show Y ∈ Iic y₀ from hY.2.le) (by simp) hY.2⟩
  have ht := joint_coefficient_difference g p hs L hL (XR Y) hx
  rw [show inverseY (XR Y) = Y from Analysis.inverseY_eq_of_root _ _ hY.2.le rfl] at ht
  apply sub_eq_zero.mp
  rw [← ht.tsum_eq]
  refine Eq.trans ?_ (show (∑' _ : ℕ, (0 : ℝ)) = 0 from tsum_zero)
  apply tsum_congr
  intro k
  by_cases hp : ∃ i, 0 < L i
  · cases k with
    | zero => rw [joint_initial_coefficient g p hs L hL, sub_self, zero_mul]
    | succ k => rw [h hp _ (Nat.succ_pos k), sub_self, zero_mul]
  · have hzero : L = 0 := by
      funext i
      exact le_antisymm (le_of_not_gt (fun hi => hp ⟨i, hi⟩)) (hL i)
    subst L
    rw [joint_normalized_cusp_coefficient g p k hs, sub_self, zero_mul]

end WP.TightMoments

end
