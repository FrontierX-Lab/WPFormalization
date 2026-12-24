import Papers.WP.Proof.Critical.SupercriticalEndpointWaists.CapScoreCount
import Papers.WP.Proof.RandomGeometry.V5Dense.DenseCapMarkTransform
import Papers.WP.Proof.RandomGeometry.V5Dense.DensePhysicalWaist

/-! All-mark and compact-mark tail control for the actual single-waist
counts in the last part of Appendix Q. -/

noncomputable section
set_option autoImplicit false

universe u v w z

namespace WP.V5.EndpointWaists

open Set MeasureTheory Filter WP.External WP.RandomGeometry WP.V5.DenseGeometry
open WP.V5.Stage1.SinglePlanar WP.V5.Stage1.SupercriticalPlanarScore
open WP.V5.DenseCapCount WP.V5.DenseShifts WP.V5.DenseScales
open scoped BigOperators ENNReal Topology

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  (H : HyperbolicCurveGeometry.{u, v, w} G)
  (T : MulticurveTopology.{u, v, w, z} G H) (MI : MirzakhaniIntegration G H T)

include T MI in
/-- The all-length single-waist mean at the normalized score window.
The exact factor `Q/S² = 1/M₂(x)` gives the original mark weights. -/
theorem capScoreCount_mean_le_weighted :
    ∃ A : ℝ, 0 < A ∧ ∀ g n : ℕ, 2 ≤ g → 2 ≤ n →
      A ≤ min (2 * (g : ℝ) - 1) ((n - 1 : ℕ) : ℝ) →
      ∀ t : ℝ, 0 ≤ t → ∀ marks : Set ℝ,
        (∫ X : G.Moduli g n (fun _ => 0), (capScoreCount H X t marks : ℝ)
          ∂wpProbability G g n) ≤
        3 * t ^ 2 * ∑ j ∈ capScoreMarkIndices g n marks,
          denseCapMarkWeight P (primitiveSaddleX g n) j *
            Real.exp (capScoreRadius P g n (j + 2) t) := by
  classical
  obtain ⟨A, hA, hMean⟩ := actual_supercritical_one_waist_bound H T MI
  refine ⟨A, hA, ?_⟩
  intro g n hg hn hA' t ht marks
  obtain ⟨_, hType⟩ := hMean g n hg hn hA'
  obtain ⟨_, _, hQ, hM, hS⟩ := dense_parameters_positive P g n (by omega) hn
  have hS2 : denseS P g n ^ 2 = denseQ g n * areaMoment P 2 (primitiveSaddleX g n) :=
    Real.sq_sqrt (mul_pos hQ hM).le
  simp only [capScoreCount, Nat.cast_sum]
  rw [integral_finsetSum _ (fun j _ =>
    single_planar_integrable G T MI hg (j + 2) _), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hkn : j + 2 ≤ n := by
    have hn' := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    omega
  have hr : 0 ≤ capScoreRadius P g n (j + 2) t := by
    unfold capScoreRadius
    push_cast
    have hnum : (0 : ℝ) ≤ (j : ℝ) + 2 - 1 := by
      have hj' : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      linarith
    exact div_nonneg (mul_nonneg ht hnum) hS.le
  refine (hType (j + 2) (by omega) hkn _ hr).trans_eq ?_
  change 3 * denseQ g n * _ * _ * _ = _
  simp only [capScoreRadius, div_pow, mul_pow, hS2, denseCapMarkWeight, Nat.cast_add,
    Nat.cast_ofNat]
  field_simp [hQ.ne', hM.ne']
  ring

include T MI in
private theorem score_weighted_bound_eventually (n : ℕ → ℕ) (hn : DenseGrowth n) :
    ∀ᶠ g in atTop, 2 ≤ g ∧ 2 ≤ n g ∧
      ∀ t : ℝ, 0 ≤ t → ∀ marks : Set ℝ,
        (∫ X : G.Moduli g (n g) (fun _ => 0), (capScoreCount H X t marks : ℝ)
          ∂wpProbability G g (n g)) ≤
        3 * t ^ 2 * ∑ j ∈ capScoreMarkIndices g (n g) marks,
          denseCapMarkWeight P (primitiveSaddleX g (n g)) j *
            Real.exp (capScoreRadius P g (n g) (j + 2) t) := by
  obtain ⟨A, _, hA⟩ := capScoreCount_mean_le_weighted H T MI
  obtain ⟨N, hN⟩ := exists_nat_ge (A + 2)
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    (dense_cusps_tendsto n hn).eventually_ge_atTop 2,
    eventually_ge_atTop N,
    (dense_cusps_tendsto n hn).eventually_ge_atTop N] with g hg hn₂ hgN hnN
  refine ⟨hg, hn₂, hA g (n g) hg hn₂ (le_min ?_ ?_)⟩
  · have h := (Nat.cast_le (α := ℝ)).mpr hgN
    linarith
  · have h := (Nat.cast_le (α := ℝ)).mpr hnN
    rw [Nat.cast_sub (show 1 ≤ n g by omega), Nat.cast_one]
    linarith

private theorem subcubic_score_length_le_quarter_mark (P : PsiTheory)
    (n : ℕ → ℕ) (hn : DenseGrowth n)
    (hsub : Tendsto (fun g => (n g : ℝ) / (g : ℝ) ^ 3) atTop (𝓝 0)) (W : ℝ) :
    ∀ᶠ g in atTop, ∀ t ∈ Icc (0 : ℝ) W, ∀ j : ℕ,
      capScoreRadius P g (n g) (j + 2) t ≤ capMark g (n g) (j + 2) / 4 := by
  filter_upwards [(subcubic_epsilonS_tendsto P n hn hsub).eventually_ge_atTop (4 * W),
    eventually_ge_atTop (1 : ℕ), (dense_cusps_tendsto n hn).eventually_ge_atTop 2] with
    g hscale hg hng
  intro t ht j
  have hS := (dense_parameters_positive P g (n g) hg hng).2.2.2.2
  have hcoef : 0 ≤ (((j + 2 : ℕ) : ℝ) - 1) := by
    push_cast
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    linarith
  have ht' : 4 * t ≤ denseEpsilon g (n g) * denseS P g (n g) :=
    (mul_le_mul_of_nonneg_left ht.2 (by norm_num)).trans hscale
  unfold capScoreRadius capMark
  apply (div_le_iff₀ hS).mpr
  calc
    _ ≤ denseEpsilon g (n g) * denseS P g (n g) / 4 * (((j + 2 : ℕ) : ℝ) - 1) :=
      mul_le_mul_of_nonneg_right (by linarith only [ht']) hcoef
    _ = _ := by ring

private theorem weighted_window_le_tilt (P : PsiTheory) {g n : ℕ}
    (x : ℝ) (hx : x = primitiveSaddleX g n) (hxc : x ∈ Ico (0 : ℝ) xCritical)
    (u A t : ℝ) (hA : 0 ≤ A)
    (hy : x * Real.exp (-u * denseEpsilon g n) ∈ Ico (0 : ℝ) xCritical)
    (marks : Set ℝ)
    (hwin : ∀ j ∈ capScoreMarkIndices g n marks,
      Real.exp (capScoreRadius P g n (j + 2) t) ≤
        A * Real.exp (-u * capMark g n (j + 2))) :
    (∑ j ∈ capScoreMarkIndices g n marks, denseCapMarkWeight P x j *
      Real.exp (capScoreRadius P g n (j + 2) t)) ≤
        A * (Real.exp (-u * denseEpsilon g n) *
          (areaMoment P 2 (x * Real.exp (-u * denseEpsilon g n)) / areaMoment P 2 x)) := by
  have he : denseEpsilon g n = 1 - x / xCritical := by rw [hx]; rfl
  have hs (j : ℕ) : capMark g n (j + 2) = denseEpsilon g n * ((j : ℝ) + 1) := by
    unfold capMark
    push_cast
    ring
  have hsum : HasSum (fun j : ℕ =>
      denseCapMarkWeight P x j * Real.exp (-u * capMark g n (j + 2)))
      (Real.exp (-u * denseEpsilon g n) *
        (areaMoment P 2 (x * Real.exp (-u * denseEpsilon g n)) / areaMoment P 2 x)) := by
    simpa only [hs, he] using denseCapMark_transform_eq P hxc u (by rwa [← he])
  calc
    _ ≤ ∑ j ∈ capScoreMarkIndices g n marks, denseCapMarkWeight P x j *
          (A * Real.exp (-u * capMark g n (j + 2))) := by
      exact Finset.sum_le_sum (fun j hj =>
        mul_le_mul_of_nonneg_left (hwin j hj) (denseCapMarkWeight_nonneg P hxc j))
    _ = A * (∑ j ∈ capScoreMarkIndices g n marks,
        denseCapMarkWeight P x j * Real.exp (-u * capMark g n (j + 2))) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hA
      rw [← hsum.tsum_eq]
      exact hsum.summable.sum_le_tsum _ (fun j _ =>
        mul_nonneg (denseCapMarkWeight_nonneg P hxc j) (Real.exp_pos _).le)

include T MI in
/-- The source all-mark score-prefix estimate and the exponentially small
large-mark tail. The score window allows every physical length. -/
theorem subcubic_capScoreCount_all_and_upper_tail_mean (n : ℕ → ℕ)
    (hn : DenseGrowth n) (hsub : Tendsto (fun g => (n g : ℝ) / (g : ℝ) ^ 3) atTop (𝓝 0))
    (W : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ g in atTop, ∀ t ∈ Icc (0 : ℝ) W,
      (∫ X : G.Moduli g (n g) (fun _ => 0), (capScoreCount H X t univ : ℝ)
        ∂wpProbability G g (n g)) ≤ D * t ^ 2 ∧
      ∀ M : ℝ, 0 ≤ M →
        (∫ X : G.Moduli g (n g) (fun _ => 0), (capScoreCount H X t (Ioi M) : ℝ)
          ∂wpProbability G g (n g)) ≤ D * t ^ 2 * Real.exp (-M / 4) := by
  classical
  let u : ℝ := -1 / 2
  let R : ℝ := (Real.sqrt (1 + u))⁻¹
  have hR : 0 < R := inv_pos.mpr (Real.sqrt_pos.mpr (by dsimp [u]; norm_num))
  obtain ⟨hy, hlimit⟩ := denseCapMark_shifted_moment_ratio P n hn u
    (by dsimp [u]; norm_num)
  refine ⟨3 * (2 * R), by positivity, ?_⟩
  filter_upwards [score_weighted_bound_eventually H T MI n hn,
    hy, hlimit.eventually_lt_const (show R < 2 * R by linarith),
    subcubic_score_length_le_quarter_mark P n hn hsub W] with
    g ⟨hg, hng, hmean⟩ hy hlim hlength
  let x := primitiveSaddleX g (n g)
  let Y := x * Real.exp (-u * denseEpsilon g (n g))
  have hp := dense_parameters_positive P g (n g) (by omega) hng
  have hx : x ∈ Ico (0 : ℝ) xCritical := ⟨hp.1.1.le, hp.1.2⟩
  have hy' : Y ∈ Ico (0 : ℝ) xCritical := ⟨hy.1.le, hy.2⟩
  intro t ht
  have hbd (marks : Set ℝ) (A : ℝ) (hA : 0 ≤ A)
      (hwin : ∀ j ∈ capScoreMarkIndices g (n g) marks,
        Real.exp (capScoreRadius P g (n g) (j + 2) t) ≤
          A * Real.exp (-u * capMark g (n g) (j + 2))) :
      (∫ X : G.Moduli g (n g) (fun _ => 0), (capScoreCount H X t marks : ℝ)
        ∂wpProbability G g (n g)) ≤ (3 * (2 * R)) * t ^ 2 * A := by
    refine (hmean t ht.1 marks).trans ?_
    have hz := weighted_window_le_tilt P x rfl hx u A t hA hy' marks hwin
    calc
      _ ≤ 3 * t ^ 2 * (A * (Real.exp (-u * denseEpsilon g (n g)) *
          (areaMoment P 2 Y / areaMoment P 2 x))) :=
        mul_le_mul_of_nonneg_left hz (by positivity)
      _ ≤ 3 * t ^ 2 * (A * (2 * R)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlim.le hA) (by positivity)
      _ = _ := by ring
  constructor
  · simpa only [mul_one] using hbd univ 1 zero_le_one (by
      intro j _
      rw [one_mul]
      apply Real.exp_le_exp.mpr
      have hf := hlength t ht j
      have hm : 0 ≤ capMark g (n g) (j + 2) := by
        unfold capMark
        apply mul_nonneg hp.2.1.le
        push_cast
        have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
        linarith
      dsimp only [u]
      linarith)
  · intro M _
    apply hbd (Ioi M) (Real.exp (-M / 4)) (Real.exp_pos _).le
    intro j hj
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hm : M < capMark g (n g) (j + 2) := (Finset.mem_filter.mp hj).2
    have hr := hlength t ht j
    dsimp only [u]
    linarith

include T MI in
/-- Near-zero marks carry arbitrarily little of every fixed score window.
The bound comes from a negative tilt of the normalized mark weights. -/
theorem subcubic_capScoreCount_lower_tail_mean (n : ℕ → ℕ)
    (hn : DenseGrowth n) (hsub : Tendsto (fun g => (n g : ℝ) / (g : ℝ) ^ 3) atTop (𝓝 0))
    (W m : ℝ) (hm : 0 < m) (hm₁ : m ≤ 1) :
    ∀ᶠ g in atTop, ∀ t ∈ Icc (0 : ℝ) W,
      (∫ X : G.Moduli g (n g) (fun _ => 0), (capScoreCount H X t (Iic m) : ℝ)
        ∂wpProbability G g (n g)) ≤ 6 * Real.exp (5 / 4) * t ^ 2 * Real.sqrt m := by
  classical
  let u : ℝ := m⁻¹
  let R : ℝ := (Real.sqrt (1 + u))⁻¹
  have hu : 0 < u := inv_pos.mpr hm
  have hR : 0 < R := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  obtain ⟨hy, hlimit⟩ := denseCapMark_shifted_moment_ratio P n hn u (by linarith)
  have hRle : R ≤ Real.sqrt m := by
    calc
      R ≤ (Real.sqrt u)⁻¹ := inv_anti₀ (Real.sqrt_pos.mpr hu)
        (Real.sqrt_le_sqrt (by linarith))
      _ = Real.sqrt m := by rw [show u = m⁻¹ by rfl, Real.sqrt_inv, inv_inv]
  filter_upwards [score_weighted_bound_eventually H T MI n hn, hy,
    hlimit.eventually_lt_const (show R < 2 * R by linarith),
    subcubic_score_length_le_quarter_mark P n hn hsub W] with
    g ⟨hg, hng, hmean⟩ hy hlim hlength
  let x := primitiveSaddleX g (n g)
  let Y := x * Real.exp (-u * denseEpsilon g (n g))
  have hp := dense_parameters_positive P g (n g) (by omega) hng
  have hx : x ∈ Ico (0 : ℝ) xCritical := ⟨hp.1.1.le, hp.1.2⟩
  have hy' : Y ∈ Ico (0 : ℝ) xCritical := ⟨hy.1.le, hy.2⟩
  intro t ht
  let A := Real.exp (5 / 4)
  have hA : 0 ≤ A := (Real.exp_pos _).le
  have hw : ∀ j ∈ capScoreMarkIndices g (n g) (Iic m),
      Real.exp (capScoreRadius P g (n g) (j + 2) t) ≤
        A * Real.exp (-u * capMark g (n g) (j + 2)) := by
    intro j hj
    have hmj : capMark g (n g) (j + 2) ≤ m := (Finset.mem_filter.mp hj).2
    have hur : u * capMark g (n g) (j + 2) ≤ 1 := by
      simpa only [u, inv_mul_cancel₀ hm.ne'] using mul_le_mul_of_nonneg_left hmj hu.le
    have hro := hlength t ht j
    dsimp only [A]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  refine (hmean t ht.1 (Iic m)).trans ?_
  have hz := weighted_window_le_tilt P x rfl hx u A t hA hy' (Iic m) hw
  calc
    _ ≤ 3 * t ^ 2 * (A * (Real.exp (-u * denseEpsilon g (n g)) *
        (areaMoment P 2 Y / areaMoment P 2 x))) :=
      mul_le_mul_of_nonneg_left hz (by positivity)
    _ ≤ 3 * t ^ 2 * (A * (2 * Real.sqrt m)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (hlim.le.trans (mul_le_mul_of_nonneg_left hRle (by norm_num))) hA)
        (by positivity)
    _ = _ := by dsimp only [A]; ring

end WP.V5.EndpointWaists
