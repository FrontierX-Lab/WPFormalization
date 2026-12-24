import Papers.WP.Proof.Spectral.NormalWeakH1.OperatorApprox
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Orthonormal

noncomputable section
set_option autoImplicit false
open Set Filter Finset
open scoped Topology
namespace WP.V5.Spectral.NormalWeakH1

/-- Canonical finite coefficient synthesis, retaining the actual columns. -/
def finiteSynthesis {I H : Type*} [Fintype I]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (v : I→H) :
    EuclideanSpace ℝ I →L[ℝ] H :=
  ∑ i : I, (PiLp.proj 2 (fun _ : I => ℝ) i).smulRight (v i)

theorem finiteSynthesis_apply {I H : Type*} [Fintype I]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (v : I→H) (c : EuclideanSpace ℝ I) :
    finiteSynthesis v c=∑ i : I, c i • v i := by
  simp only [finiteSynthesis,_root_.sum_apply,ContinuousLinearMap.smulRight_apply,
    PiLp.proj_apply]

/-- Actual norm convergence of every finite column controls the one common
synthesis map in operator norm, not only a separately chosen scalar test. -/
theorem finiteSynthesis_tendsto {I H : Type*} [Fintype I]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (v : ℕ→I→H) (v0 : I→H) (h : ∀ i, Tendsto (fun n=>v n i) atTop (𝓝 (v0 i))) :
    Tendsto (fun n=>finiteSynthesis (v n)) atTop (𝓝 (finiteSynthesis v0)) := by
  unfold finiteSynthesis
  apply tendsto_finsetSum univ
  intro i _
  exact (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ I) H
    (PiLp.proj 2 (fun _ : I => ℝ) i)).continuous.tendsto (v0 i) |>.comp (h i)

/-- Genuine orthonormal columns produce the normalized mass map. -/
theorem finiteSynthesis_norm {I H : Type*} [Fintype I]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v : I→H) (hv : Orthonormal ℝ v) (c : EuclideanSpace ℝ I) :
    ‖finiteSynthesis v c‖=‖c‖ := by
  have hs := hv.inner_sum (fun i=>c i) (fun i=>c i) univ
  rw [←finiteSynthesis_apply] at hs
  rw [real_inner_self_eq_norm_sq] at hs
  simp only [starRingEnd_apply,star_trivial] at hs
  have he : ‖finiteSynthesis v c‖^2=‖c‖^2 := by
    rw [hs,EuclideanSpace.norm_sq_eq]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Real.norm_eq_abs,sq_abs]
    exact (pow_two _).symm
  nlinarith [norm_nonneg (finiteSynthesis v c),norm_nonneg c]

/-- ONE smooth-family index is enough for every coefficient vector of the
original finite orthonormal weak family and its actual energy columns. -/
theorem finite_columns_eventually_rayleigh {I H K : Type*} [Fintype I]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    (v0 : I→H) (e0 : I→K) (hv : Orthonormal ℝ v0)
    (v : ℕ→I→H) (e : ℕ→I→K)
    (hV : ∀ i, Tendsto (fun n=>v n i) atTop (𝓝 (v0 i)))
    (hE : ∀ i, Tendsto (fun n=>e n i) atTop (𝓝 (e0 i)))
    (s : ℝ) (hs : 0 < s)
    (hlow : ∀ c : EuclideanSpace ℝ I,
      ‖finiteSynthesis e0 c‖^2 ≤ s*‖finiteSynthesis v0 c‖^2) :
    ∀ᶠ n in atTop, Function.Injective (finiteSynthesis (v n)) ∧
      ∀ c : EuclideanSpace ℝ I,
        ‖finiteSynthesis (e n) c‖^2 ≤ (2*s)*‖finiteSynthesis (v n) c‖^2 := by
  have hj := finiteSynthesis_tendsto v v0 hV
  have hd := finiteSynthesis_tendsto e e0 hE
  have hj0 : Tendsto (fun n=>‖finiteSynthesis (v n)-finiteSynthesis v0‖) atTop (𝓝 0) := by
    simpa using (hj.sub_const (finiteSynthesis v0)).norm
  have hd0 : Tendsto (fun n=>‖finiteSynthesis (e n)-finiteSynthesis e0‖) atTop (𝓝 0) := by
    simpa using (hd.sub_const (finiteSynthesis e0)).norm
  have hjEv := hj0.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/8))
  have hdEv := hd0.eventually (gt_mem_nhds (show 0<Real.sqrt s/8 by positivity))
  filter_upwards [hjEv,hdEv] with n hjn hdn
  apply rayleigh_stability (finiteSynthesis v0).toLinearMap (finiteSynthesis (v n)).toLinearMap
    (finiteSynthesis e0).toLinearMap (finiteSynthesis (e n)).toLinearMap s hs
    (finiteSynthesis_norm v0 hv)
    (by
      intro c
      change ‖finiteSynthesis e0 c‖^2 ≤ s*‖c‖^2
      rw [←finiteSynthesis_norm v0 hv c]
      exact hlow c)
  · intro c
    exact ((finiteSynthesis (v n)-finiteSynthesis v0).le_opNorm c).trans
      (mul_le_mul_of_nonneg_right hjn.le (norm_nonneg c))
  · intro c
    exact ((finiteSynthesis (e n)-finiteSynthesis e0).le_opNorm c).trans
      (mul_le_mul_of_nonneg_right hdn.le (norm_nonneg c))

end WP.V5.Spectral.NormalWeakH1
