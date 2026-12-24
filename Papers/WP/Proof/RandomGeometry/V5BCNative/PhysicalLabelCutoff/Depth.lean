import Papers.WP.Proof.RandomGeometry.V5BCNative.RootPrefixGeometry.ActualCouplings
import Papers.WP.Proof.RandomGeometry.V5BCNative.RandomLengthMinimum.Bound

/-! Strictly earlier actual Source cutoff depth. This leaves the terminal
vertex strictly inside the matched full prefix, without discarding k=0. -/
noncomputable section
open Filter
open scoped Topology
namespace WP.V5.Brownian.BC.PhysicalLabelCutoff
open GrowingPrefixTV

def cutoffDepth (δ : ℝ) (n : ℕ) : ℕ := floorSqrtDepth (δ/2) n

lemma sqrt_nat_tendsto : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

lemma cutoffDepth_tendsto (δ : ℝ) (hδ : 0<δ) : Tendsto (cutoffDepth δ) atTop atTop :=
  tendsto_nat_floor_atTop.comp (sqrt_nat_tendsto.const_mul_atTop (by linarith : 0<δ/2))

lemma cutoffDepth_ratio (δ : ℝ) (hδ : 0≤δ) :
    Tendsto (fun n : ℕ => (cutoffDepth δ n : ℝ)/Real.sqrt (n : ℝ)) atTop (𝓝 (δ/2)) :=
  (tendsto_nat_floor_mul_div_atTop (by linarith : 0≤δ/2)).comp sqrt_nat_tendsto

lemma cutoffDepth_strictly_inside (δ : ℝ) (hδ : 0<δ) :
    ∀ᶠ n : ℕ in atTop,cutoffDepth δ n<floorSqrtDepth δ n := by
  have hg := (sqrt_nat_tendsto.const_mul_atTop (by linarith : 0<δ/2)).eventually_gt_atTop 1
  filter_upwards [hg] with n hn
  unfold cutoffDepth floorSqrtDepth
  have ha : 0≤δ/2*Real.sqrt (n : ℝ) := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hf := Nat.floor_le ha
  have he := Nat.lt_floor_add_one (δ*Real.sqrt (n : ℝ))
  by_contra h
  have hh : (⌊δ*Real.sqrt (n : ℝ)⌋₊ : ℝ)≤(⌊δ/2*Real.sqrt (n : ℝ)⌋₊ : ℝ) :=
    Nat.cast_le.mpr (Nat.le_of_not_gt h)
  nlinarith

lemma quarter_root_eq (n : ℕ) : Real.sqrt (Real.sqrt (n : ℝ))=(n : ℝ)^((1:ℝ)/4) := by
  rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,←Real.rpow_mul (Nat.cast_nonneg n)]
  norm_num

lemma radius_depth_ratio (δ : ℝ) (hδ : 0<δ) :
    Tendsto (fun n : ℕ => Real.sqrt (Real.sqrt (n : ℝ))/Real.sqrt (cutoffDepth δ n : ℝ))
      atTop (𝓝 (1/Real.sqrt (δ/2))) := by
  have hs := (Real.continuous_sqrt.tendsto (δ/2)).comp (cutoffDepth_ratio δ hδ.le)
  have hlim : Tendsto (fun n : ℕ => 1/Real.sqrt ((cutoffDepth δ n : ℝ)/Real.sqrt (n : ℝ)))
      atTop (𝓝 (1/Real.sqrt (δ/2))) :=
    tendsto_const_nhds.div hs (ne_of_gt (Real.sqrt_pos.mpr (by linarith : 0<δ/2)))
  apply hlim.congr'
  apply Filter.Eventually.of_forall
  intro n
  dsimp only
  rw [Real.sqrt_div (Nat.cast_nonneg (cutoffDepth δ n)),one_div_div]

end WP.V5.Brownian.BC.PhysicalLabelCutoff
