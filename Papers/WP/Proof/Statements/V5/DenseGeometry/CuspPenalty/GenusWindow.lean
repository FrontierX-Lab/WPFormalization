import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.EvaluationSeries
import Papers.WP.Proof.RandomGeometry.V5Dense.DenseMomentCritical
import Papers.WP.Proof.V5.ShortCurves.Proofs.FS3.SaddleScalars

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace WP.V5.DenseGeometry.GenusBridge
open Set Filter WP.Analysis WP.RandomGeometry WP.V5.DenseM2 WP.V5.Stage1.ShortFS3
open scoped Topology

lemma planar_first_limit (P : PsiTheory) :
    Tendsto (markedF P 0 1) (𝓝[<] xCritical)
      (𝓝 (generalPlanarTotalWeight P xCritical*xCritical^2/2)) := by
  have ht := ((planar_total_weight_tendsto_critical P).mul
    ((tendsto_id.mono_left nhdsWithin_le_nhds).pow 2)).div_const 2
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin,
    (eventually_gt_nhds xCritical_pos_parameter).filter_mono nhdsWithin_le_nhds] with x hxc hxp
  have he := general_planar_total_weight_eq_phi_first P x ⟨hxp,hxc⟩
  have hm := (eq_div_iff (pow_ne_zero 2 hxp.ne')).mp he
  change generalPlanarTotalWeight P x*x^2/2=markedF P 0 1 x
  nlinarith

lemma planar_bounds (P : PsiTheory) :
    ∃ M x₀ : ℝ, 1 ≤ M ∧ 0 < x₀ ∧ x₀ < xCritical ∧
      ∀ x ∈ Ioo x₀ xCritical,
        0 ≤ markedF P 0 1 x ∧ markedF P 0 1 x ≤ M ∧
        0 ≤ markedF P 0 2 x ∧ markedF P 0 2 x ≤ M := by
  let L := generalPlanarTotalWeight P xCritical*xCritical^2/2
  let M := |L|+|y₀|+1
  have hM : 1 ≤ M := by dsimp [M];linarith [abs_nonneg L,abs_nonneg y₀]
  have hL : L < M := by dsimp [M];linarith [le_abs_self L,abs_nonneg y₀]
  have hy : y₀ < M := by dsimp [M];linarith [le_abs_self y₀,abs_nonneg L]
  have h1 := (planar_first_limit P).eventually (eventually_lt_nhds hL)
  have h2 := (planar_second_tendsto_critical P).eventually (eventually_lt_nhds hy)
  have he : ∀ᶠ x in 𝓝[<] xCritical, markedF P 0 1 x ≤ M ∧ markedF P 0 2 x ≤ M := by
    filter_upwards [h1,h2] with x a b
    exact ⟨a.le,b.le⟩
  rw [eventually_nhdsWithin_iff] at he
  obtain ⟨δ,hδ,he⟩ := Metric.eventually_nhds_iff.mp he
  let x₀ := max (xCritical/2) (xCritical-δ/2)
  have hx0 : 0 < x₀ := (half_pos xCritical_pos_parameter).trans_le (le_max_left _ _)
  have hxc : x₀ < xCritical := max_lt_iff.mpr ⟨half_lt_self xCritical_pos_parameter,by linarith⟩
  refine ⟨M,x₀,hM,hx0,hxc,?_⟩
  intro x hx
  have hxp : 0 < x := hx0.trans hx.1
  have hb := he (show dist x xCritical < δ by
    rw [Real.dist_eq,abs_of_neg (sub_neg.mpr hx.2)]
    have hm : xCritical-δ/2 ≤ x₀ := le_max_right _ _
    linarith [hx.1]) hx.2
  have hp (p : ℕ) (hpos : 1 ≤ p) : 0 ≤ markedF P 0 p x := (norm_nonneg _).trans
    (EvaluationBridge.marked_norm_le P 0 p hpos x ⟨hxp.le,hx.2⟩ 0 (by simpa only [norm_zero] using hxp.le))
  exact ⟨hp 1 (by omega),hb.1,hp 2 (by omega),hb.2⟩

/-- A fixed high-density threshold places EVERY actual primitive saddle
in the required interval; no sequence, compatibility or limit field is assumed. -/
theorem saddle_above (x₀ : ℝ) (hx0 : 0 < x₀) (hxc : x₀ < xCritical) :
    ∃ K : ℝ, 0 < K ∧ ∀ g n : ℕ, 2 ≤ g → K*(g : ℝ) ≤ n →
      2 ≤ n ∧ primitiveSaddleX g n ∈ Ioo x₀ xCritical := by
  let K := 2*|Psi x₀|+2
  have hK : 2 ≤ K := by dsimp [K];linarith [abs_nonneg (Psi x₀)]
  refine ⟨K,by linarith,?_⟩
  intro g n hg hn
  have hgR : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have hnR : (2 : ℝ) ≤ n := by nlinarith
  have hn2 : 2 ≤ n := by exact_mod_cast hnR
  have hs := source_saddle_spec g n hg hn2
  refine ⟨hn2,?_,hs.1.2⟩
  by_contra hnot
  have hle : primitiveSaddleX g n ≤ x₀ := le_of_not_gt hnot
  have hm := Psi_strictMonoOn.monotoneOn hs.1 ⟨hx0,hxc⟩ hle
  have hh : (complexity g 1 : ℝ)=2*(g : ℝ)-1 := primitive_complexity g (by omega)
  have hncast : ((n-1 : ℕ) : ℝ)=(n : ℝ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  have hab : 0 ≤ |Psi x₀| := abs_nonneg _
  have hprod := mul_le_mul_of_nonneg_left (hm.trans (le_abs_self _))
    (show (0 : ℝ) ≤ complexity g 1 by positivity)
  rw [hs.2,hh,hncast] at hprod
  dsimp only [K] at hn
  nlinarith

end WP.V5.DenseGeometry.GenusBridge
