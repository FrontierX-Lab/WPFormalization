import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology
namespace WP.V5.Spectral.NormalWeakH1

/-- The finite-dimensional pointwise-on-basis convergence really controls
ALL coefficient vectors at once in operator norm. -/
theorem operator_tendsto_of_basis
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {I : Type*} [Fintype I] (b : Module.Basis I ℝ E)
    (A : ℕ→E→L[ℝ] H) (A0 : E→L[ℝ] H)
    (hA : ∀ i, Tendsto (fun n => A n (b i)) atTop (𝓝 (A0 (b i)))) :
    Tendsto A atTop (𝓝 A0) := by
  obtain ⟨C,hC,hbound⟩ := b.exists_opNorm_le (F:=H)
  apply Metric.tendsto_nhds.mpr
  intro eps heps
  have hd : 0 < eps/(C+1) := by positivity
  have hev : ∀ᶠ n in atTop, ∀ i : I,
      ‖(A n-A0) (b i)‖ < eps/(C+1) := by
    apply Filter.eventually_all.mpr
    intro i
    have hh : Tendsto (fun n => ‖A n (b i)-A0 (b i)‖) atTop (𝓝 0) := by
      simpa using ((hA i).sub_const (A0 (b i))).norm
    exact hh.eventually (gt_mem_nhds hd)
  filter_upwards [hev] with n hn
  rw [dist_eq_norm]
  calc
    _ ≤ C*(eps/(C+1)) := hbound hd.le (fun i => (hn i).le)
    _ = C*eps/(C+1) := by ring
    _ < eps := (div_lt_iff₀ (by positivity : 0 < C+1)).mpr (by nlinarith)

/-- Quantitative mass/energy perturbation of a true normalized coefficient
map. Injectivity and the doubled Rayleigh bound are conclusions. -/
theorem rayleigh_stability
    {E H K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    (J Jn : E→ₗ[ℝ] H) (D Dn : E→ₗ[ℝ] K) (s : ℝ) (hs : 0 < s)
    (hJ : ∀ x, ‖J x‖=‖x‖)
    (hD : ∀ x, ‖D x‖^2 ≤ s*‖x‖^2)
    (hMass : ∀ x, ‖Jn x-J x‖ ≤ (1/8:ℝ)*‖x‖)
    (hEnergy : ∀ x, ‖Dn x-D x‖ ≤ (Real.sqrt s/8)*‖x‖) :
    Function.Injective Jn ∧ ∀ x, ‖Dn x‖^2 ≤ (2*s)*‖Jn x‖^2 := by
  have hlow (x : E) : (7/8:ℝ)*‖x‖ ≤ ‖Jn x‖ := by
    have hh := norm_le_norm_add_norm_sub (Jn x) (J x)
    rw [hJ x] at hh
    linarith [hMass x]
  have hi : Function.Injective Jn := by
    apply (LinearMap.ker_eq_bot).mp
    apply le_antisymm ?_ bot_le
    intro x hx
    change x=0
    have hh := hlow x
    have heq : Jn x=0 := hx
    rw [heq,norm_zero] at hh
    exact norm_eq_zero.mp (by linarith [norm_nonneg x])
  refine ⟨hi,?_⟩
  intro x
  have hd : ‖D x‖ ≤ Real.sqrt s*‖x‖ := by
    have hh := hD x
    have hsq : (Real.sqrt s*‖x‖)^2=s*‖x‖^2 := by rw [mul_pow,Real.sq_sqrt hs.le]
    nlinarith [norm_nonneg (D x),mul_nonneg (Real.sqrt_nonneg s) (norm_nonneg x)]
  have hu : ‖Dn x‖ ≤ (9/8:ℝ)*Real.sqrt s*‖x‖ := by
    have hh := norm_le_norm_add_norm_sub (D x) (Dn x)
    rw [norm_sub_rev] at hh
    nlinarith [hEnergy x]
  have hu2 := sq_le_sq₀ (norm_nonneg (Dn x)) (by positivity) |>.mpr hu
  have hl2 := sq_le_sq₀ (by positivity) (norm_nonneg (Jn x)) |>.mpr (hlow x)
  have hsq : ((9/8:ℝ)*Real.sqrt s*‖x‖)^2=(81/64:ℝ)*s*‖x‖^2 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt hs.le]
    ring
  rw [hsq] at hu2
  have hh := mul_le_mul_of_nonneg_left hl2 (show 0 ≤ 2*s by positivity)
  nlinarith [mul_nonneg hs.le (sq_nonneg ‖x‖)]

/-- ONE eventual index controls EVERY coefficient vector of the same
finite basis, preserving dimension and doubling the true Rayleigh bound. -/
theorem eventually_rayleigh_stability_of_basis
    {E H K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    {I : Type*} [Fintype I] (b : Module.Basis I ℝ E)
    (J : E→L[ℝ] H) (D : E→L[ℝ] K)
    (Jn : ℕ→E→L[ℝ] H) (Dn : ℕ→E→L[ℝ] K)
    (hJn : ∀ i, Tendsto (fun n => Jn n (b i)) atTop (𝓝 (J (b i))))
    (hDn : ∀ i, Tendsto (fun n => Dn n (b i)) atTop (𝓝 (D (b i))))
    (s : ℝ) (hs : 0 < s)
    (hJ : ∀ x, ‖J x‖=‖x‖) (hD : ∀ x, ‖D x‖^2 ≤ s*‖x‖^2) :
    ∀ᶠ n in atTop, Function.Injective (Jn n) ∧
      ∀ x, ‖Dn n x‖^2 ≤ (2*s)*‖Jn n x‖^2 := by
  have hj : Tendsto (fun n => ‖Jn n-J‖) atTop (𝓝 0) := by
    simpa using ((operator_tendsto_of_basis b Jn J hJn).sub_const J).norm
  have hd : Tendsto (fun n => ‖Dn n-D‖) atTop (𝓝 0) := by
    simpa using ((operator_tendsto_of_basis b Dn D hDn).sub_const D).norm
  have hjEv := hj.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/8))
  have hdEv := hd.eventually (gt_mem_nhds (show 0 < Real.sqrt s/8 by positivity))
  filter_upwards [hjEv,hdEv] with n hjn hdn
  apply rayleigh_stability J.toLinearMap (Jn n).toLinearMap D.toLinearMap (Dn n).toLinearMap s hs hJ hD
  · intro x
    exact ((Jn n-J).le_opNorm x).trans (mul_le_mul_of_nonneg_right hjn.le (norm_nonneg x))
  · intro x
    exact ((Dn n-D).le_opNorm x).trans (mul_le_mul_of_nonneg_right hdn.le (norm_nonneg x))

/-- A genuine positive spectral buffer admits explicit perturbation radii. -/
theorem exists_rayleigh_buffer (s u : ℝ) (hs : 0 ≤ s) (hu : s < u) :
    ∃ delta : ℝ, 0 < delta ∧ delta < 1 ∧
      Real.sqrt s+delta ≤ Real.sqrt u*(1-delta) := by
  have hroot : Real.sqrt s < Real.sqrt u := Real.sqrt_lt_sqrt hs hu
  let delta := min (1/2:ℝ) ((Real.sqrt u-Real.sqrt s)/(2*(Real.sqrt u+1)))
  have hd : 0 < delta := by dsimp [delta];positivity
  have hd1 : delta < 1 := by
    have hh := min_le_left (1/2:ℝ) ((Real.sqrt u-Real.sqrt s)/(2*(Real.sqrt u+1)))
    dsimp [delta]
    linarith
  have hden : 0 < 2*(Real.sqrt u+1) := by positivity
  have hh : delta*(2*(Real.sqrt u+1)) ≤ Real.sqrt u-Real.sqrt s :=
    (le_div_iff₀ hden).mp (min_le_right _ _)
  refine ⟨delta,hd,hd1,?_⟩
  nlinarith [mul_nonneg hd.le (Real.sqrt_nonneg u)]

/-- Arbitrarily small positive buffers, not only a fixed factor-two loss. -/
theorem rayleigh_buffer_stability
    {E H K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    (J Jn : E→ₗ[ℝ] H) (D Dn : E→ₗ[ℝ] K) (s u delta : ℝ)
    (hs : 0 ≤ s) (hu : s < u) (_hd : 0 ≤ delta) (hd1 : delta < 1)
    (hbuffer : Real.sqrt s+delta ≤ Real.sqrt u*(1-delta))
    (hJ : ∀ x, ‖J x‖=‖x‖) (hD : ∀ x, ‖D x‖^2 ≤ s*‖x‖^2)
    (hMass : ∀ x, ‖Jn x-J x‖ ≤ delta*‖x‖)
    (hEnergy : ∀ x, ‖Dn x-D x‖ ≤ delta*‖x‖) :
    Function.Injective Jn ∧ ∀ x, ‖Dn x‖^2 ≤ u*‖Jn x‖^2 := by
  have hlow (x : E) : (1-delta)*‖x‖ ≤ ‖Jn x‖ := by
    have hh := norm_le_norm_add_norm_sub (Jn x) (J x)
    rw [hJ x] at hh
    linarith [hMass x]
  have hi : Function.Injective Jn := by
    apply (LinearMap.ker_eq_bot).mp
    apply le_antisymm ?_ bot_le
    intro x hx
    change x=0
    have hh := hlow x
    have hzero : Jn x=0 := hx
    rw [hzero,norm_zero] at hh
    have hm : 0 ≤ 1-delta := by linarith
    have hnorm : ‖x‖=0 := by nlinarith [norm_nonneg x]
    exact norm_eq_zero.mp hnorm
  refine ⟨hi,?_⟩
  intro x
  have hdNorm : ‖D x‖ ≤ Real.sqrt s*‖x‖ := by
    have hh := hD x
    have heq : (Real.sqrt s*‖x‖)^2=s*‖x‖^2 := by rw [mul_pow,Real.sq_sqrt hs]
    nlinarith [norm_nonneg (D x),mul_nonneg (Real.sqrt_nonneg s) (norm_nonneg x)]
  have huNorm : ‖Dn x‖ ≤ (Real.sqrt s+delta)*‖x‖ := by
    have hh := norm_le_norm_add_norm_sub (D x) (Dn x)
    rw [norm_sub_rev] at hh
    linarith [hEnergy x]
  have hfinal : ‖Dn x‖ ≤ Real.sqrt u*‖Jn x‖ := by
    calc
      _ ≤ (Real.sqrt s+delta)*‖x‖ := huNorm
      _ ≤ (Real.sqrt u*(1-delta))*‖x‖ := mul_le_mul_of_nonneg_right hbuffer (norm_nonneg x)
      _ = Real.sqrt u*((1-delta)*‖x‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hlow x) (Real.sqrt_nonneg u)
  have hsq := (sq_le_sq₀ (norm_nonneg (Dn x)) (by positivity)).mpr hfinal
  simpa only [mul_pow,Real.sq_sqrt (hs.trans hu.le)] using hsq

end WP.V5.Spectral.NormalWeakH1
