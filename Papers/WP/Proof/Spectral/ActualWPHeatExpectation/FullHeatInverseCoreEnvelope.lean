import Papers.WP.Proof.Spectral.ActualWPHeatExpectation.PrimitiveHeatInversePeriod
import Papers.WP.Proof.Spectral.RegularizedHeatSource.OrbitalExtension

/-! A uniform bound on the ACTUAL full absolute primitive/repetition heat:
area controls every noncore; only the genuine finite short simple cores
carry inverse physical periods. No desired expected-count bound is assumed. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped BigOperators MatrixGroups UpperHalfPlane
namespace WP.V5.Stage1.RegularizedHeat.HeatExpectation
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicCollar WP.External.HyperbolicPacking
open WP.V5.Stage1.OrbitalGaussian WP.Task2.CoefficientsWindows

def inverseShortCoreSum (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma]
    [IsCancelSMul Gamma ℍ] (hf : OrbitSurface.area Gamma univ ≠ ⊤) : ℝ :=
  ∑ gamma ∈ shortCoreClasses Gamma hf, 1 / Classes.length Gamma gamma

theorem full_absolute_heat_inverse_core_envelope (K : Set ℂ) (hK : IsCompact K)
    (hKre : ∀ z ∈ K, 0 < z.re) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Gamma : Subgroup SL(2, ℝ))
      [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
      (hf : OrbitSurface.area Gamma univ ≠ ⊤) (z : ℂ), z ∈ K →
      (∑' p : Classes.Primitive Gamma × ℕ,
        ‖cutoffHeatRepetition (Classes.length Gamma p.1) (fun _ => 0) z p.2‖) ≤
        C * ((OrbitSurface.area Gamma univ).toReal + inverseShortCoreSum Gamma hf) := by
  classical
  obtain ⟨C0, c0, hC0, hc0, hkernel⟩ := geodesicHeatKernel_uniform_gaussian K hK hKre
  obtain ⟨CN, hCN, hnoncore⟩ := actual_noncore_gaussian_sum c0 hc0
  let U := C0 * Real.sqrt (Real.pi / c0)
  let V := C0 / Real.sinh epsilon
  have hU : 0 < U := by dsimp [U]; positivity
  have hsE : 0 < Real.sinh epsilon := Real.sinh_pos_iff.mpr (by norm_num [epsilon])
  have hV : 0 < V := div_pos hC0 hsE
  refine ⟨U + V * CN, by positivity, ?_⟩
  intro Gamma _ _ hf z hz
  let f := fun p : Classes.Primitive Gamma × ℕ =>
    ‖cutoffHeatRepetition (Classes.length Gamma p.1) (fun _ => 0) z p.2‖
  let core := fun p : Classes.Primitive Gamma × ℕ =>
    if p.1 ∈ shortCoreClasses Gamma hf then f p else 0
  let noncore := fun p : Classes.Primitive Gamma × ℕ =>
    if p.1 ∈ shortCoreClasses Gamma hf then 0 else f p
  have hfs : Summable f :=
    (full_orbital_heat_summable Gamma hf z (hKre z hz)).norm
  have hf0 (p) : 0 ≤ f p := norm_nonneg _
  have hc0' (p) : 0 ≤ core p := by dsimp [core]; split_ifs <;> positivity
  have hn0 (p) : 0 ≤ noncore p := by dsimp [noncore]; split_ifs <;> positivity
  have hcs : Summable core := hfs.of_nonneg_of_le hc0' (by
    intro p; dsimp [core]; split_ifs <;> first | exact le_rfl | exact hf0 p)
  have hns : Summable noncore := hfs.of_nonneg_of_le hn0 (by
    intro p; dsimp [noncore]; split_ifs <;> first | exact hf0 p | exact le_rfl)
  have hrep (gamma : Classes.Primitive Gamma) := full_repetition_norm_tsum_inverse_period
    (Classes.length Gamma gamma) C0 c0 (Classes.length_pos Gamma gamma) hC0 hc0 z
    (hkernel z hz)
  have hsupport (gamma : Classes.Primitive Gamma) (hg : gamma ∉ shortCoreClasses Gamma hf) :
      (∑' n : ℕ, core (gamma, n)) = 0 := by simp only [core, ite_eq_right hg, tsum_zero]
  have hct : (∑' p, core p) ≤ U * inverseShortCoreSum Gamma hf := by
    rw [hcs.tsum_prod, tsum_eq_sum hsupport]
    calc
      _ ≤ ∑ gamma ∈ shortCoreClasses Gamma hf, U / Classes.length Gamma gamma := by
        apply Finset.sum_le_sum
        intro gamma hg
        simpa only [core, ite_eq_left hg, f] using (hrep gamma).2
      _ = _ := by
        unfold inverseShortCoreSum
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro gamma _
        ring
  have hbound (p : Classes.Primitive Gamma × ℕ) :
      noncore p ≤ V * actualNoncoreGaussianWeight Gamma c0 p := by
    by_cases hg : p.1 ∈ shortCoreClasses Gamma hf
    · simp only [noncore, ite_eq_left hg]
      exact mul_nonneg hV.le (actualNoncoreGaussianWeight_nonneg Gamma c0 p)
    · have hlen : 2 * epsilon ≤ Classes.length Gamma p.1 :=
        not_lt.mp (fun hh => hg ((mem_shortCoreClasses Gamma hf p.1).mpr hh))
      let ell := Classes.length Gamma p.1
      let u := ((p.2 : ℝ) + 1) * ell
      have hell : 0 < ell := Classes.length_pos Gamma p.1
      have hellu : ell ≤ u := by dsimp [u]; nlinarith [Nat.cast_nonneg (α := ℝ) p.2]
      have hu : 0 < u := hell.trans_le hellu
      have hs : 0 < Real.sinh (u / 2) := Real.sinh_pos_iff.mpr (half_pos hu)
      have hmono : Real.sinh epsilon ≤ Real.sinh (u / 2) := Real.sinh_le_sinh.mpr (by
        change 2 * epsilon ≤ ell at hlen
        linarith)
      have he : f p = ell * ‖geodesicHeatKernel z u‖ / Real.sinh (u / 2) := by
        dsimp [f]
        simp only [cutoffHeatRepetition, sub_zero, mul_one]
        change ‖(ell : ℂ) * geodesicHeatKernel z u / (Real.sinh (u / 2) : ℂ)‖ = _
        rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hell,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
      simp only [noncore, ite_eq_right hg, actualNoncoreGaussianWeight, ite_eq_left hlen]
      rw [he]
      calc
        _ ≤ (ell * (C0 * Real.exp (-c0 * u ^ 2))) / Real.sinh (u / 2) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hkernel z hz u) hell.le) hs.le
        _ ≤ (ell * (C0 * Real.exp (-c0 * u ^ 2))) / Real.sinh epsilon :=
          div_le_div_of_nonneg_left (by positivity) hsE hmono
        _ = _ := by dsimp [V, u, ell]; ring
  obtain ⟨hgn, hgt⟩ := hnoncore Gamma hf
  have hnt : (∑' p, noncore p) ≤ V * CN * (OrbitSurface.area Gamma univ).toReal := by
    calc
      _ ≤ ∑' p, V * actualNoncoreGaussianWeight Gamma c0 p :=
        hns.tsum_le_tsum hbound (hgn.mul_left V)
      _ = V * ∑' p, actualNoncoreGaussianWeight Gamma c0 p := tsum_mul_left
      _ ≤ V * (CN * (OrbitSurface.area Gamma univ).toReal) :=
        mul_le_mul_of_nonneg_left hgt hV.le
      _ = _ := by ring
  have hsum : f = fun p => core p + noncore p := by
    funext p; dsimp [core, noncore]; split_ifs <;> simp only [add_zero, zero_add]
  change (∑' p, f p) ≤ _
  rw [hsum, hcs.tsum_add hns]
  have hi0 : 0 ≤ inverseShortCoreSum Gamma hf := by
    unfold inverseShortCoreSum
    exact Finset.sum_nonneg (fun gamma _ => by
      have hlen := Classes.length_pos Gamma gamma
      positivity)
  have hA : 0 ≤ (OrbitSurface.area Gamma univ).toReal := ENNReal.toReal_nonneg
  have hUA := mul_nonneg hU.le hA
  have hVI := mul_nonneg (mul_nonneg hV.le hCN.le) hi0
  nlinarith

end WP.V5.Stage1.RegularizedHeat.HeatExpectation
