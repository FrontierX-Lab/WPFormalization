import Papers.WP.Proof.Volumes.FixedGenusAdjacentCuspRatio
import Papers.WP.Proof.Coefficients.V5CoefficientsVolume.PositiveVolumes

/-! One and two fixed cusp removals in the original physical normalization.
The only asymptotic input is the independently published Manin--Zograf tail,
through its already proved adjacent-cusp ratio. Every genus is fixed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v
namespace WP.V5.Stage1.HTMoments
open WP.External WP.V5.Stage1.HTStatementAudit Filter
open scoped Topology

lemma fixed_genus_one_cusp_removal (P : WP.PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (g : ℕ) :
    Tendsto (fun n : ℕ => (n:ℝ)*WP.volumeModel P g (n-1)/WP.volumeModel P g n)
      atTop (𝓝 (WP.xCritical/(2*Real.pi^2))) := by
  have h := (fixed_genus_adjacent_cusp_ratio P G g).comp (tendsto_sub_atTop_nat 1)
  apply h.congr'
  filter_upwards [eventually_ge_atTop (4:ℕ)] with n hn
  have hprev : n-1+1=n := by omega
  dsimp only [Function.comp_apply]
  rw [hprev, WP.Geometry.cuspVolume_eq_volumeModel P G g (n-1) (by unfold WP.Stable; omega),
    WP.Geometry.cuspVolume_eq_volumeModel P G g n (by unfold WP.Stable; omega)]
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  congr 2
  ring

lemma fixed_genus_two_cusp_removal (P : WP.PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (g : ℕ) :
    Tendsto (fun n : ℕ => (n:ℝ)*((n:ℝ)-1)*WP.volumeModel P g (n-2)/WP.volumeModel P g n)
      atTop (𝓝 ((WP.xCritical/(2*Real.pi^2))^2)) := by
  have h := fixed_genus_one_cusp_removal P G g
  have ht := h.mul (h.comp (tendsto_sub_atTop_nat 1))
  rw [← pow_two] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (5:ℕ)] with n hn
  have hv : WP.volumeModel P g (n-1) ≠ 0 := by
    have hp := WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G g (n-1)
      (by unfold WP.Stable; omega) (by omega)
    rw [WP.Geometry.cuspVolume_eq_volumeModel P G g (n-1) (by unfold WP.Stable; omega)] at hp
    exact hp.ne'
  dsimp only [Function.comp_apply]
  rw [Nat.sub_sub, show (1:ℕ)+1=2 by rfl, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  field_simp [hv]

lemma fixed_removal_fraction (k : ℕ) :
    Tendsto (fun n : ℕ => ((n:ℝ)-(k:ℝ))/(n:ℝ)) atTop (𝓝 1) := by
  have h := tendsto_const_div_atTop_nhds_zero_nat (k:ℝ)
  have ht := (tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop)).sub h
  have ht' : Tendsto (fun n : ℕ => 1-(k:ℝ)/(n:ℝ)) atTop (𝓝 1) := by simpa using ht
  apply ht'.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  field_simp

end WP.V5.Stage1.HTMoments
