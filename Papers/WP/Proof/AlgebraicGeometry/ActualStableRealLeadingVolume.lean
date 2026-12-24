import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNPositiveSlices

/-! Top homogeneous volume from the actual fixed-boundary measure and the joint pairing. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading

open WP.External MeasureTheory WP.V5.GenuineChildCut Filter
open scoped _root_.Topology
variable {g n : ℕ}

def weight (g : ℕ) (d : List ℕ) :=
  WP.weighted geometricPsi g (d.map Int.ofNat)

def amplitude (g : ℕ) (L : Fin n → ℝ) : ℝ :=
  ∑ d ∈ WP.degreeTuples g n,
    weight g (List.ofFn d) * ∏ i, L i ^ (2 * d i) / ((2 * d i + 1).factorial : ℝ)

theorem top (h : PhysicalApproximation) (hs : WP.Stable g n) (d : Fin n → ℕ)
    (hd : ∑ i, d i = WP.dimension g n) :
    geometricBracket (physicalClasses h g n) d =
      weight g (List.ofFn d) * 4 ^ (∑ i, d i) := by
  unfold geometricBracket weight WP.weighted WP.doubleWeight
  rw [ite_eq_left ⟨hs, hd.le⟩, Nat.sub_eq_zero_of_le hd.ge]
  dsimp only
  rw [mixed_identity hs _ (physical_atlas h), ← geometricPsi_ofFn hs]
  simp only [Nat.factorial_zero, Nat.cast_one, pow_zero, mul_one, div_one,
    List.map_ofFn, List.prod_ofFn, Function.comp_apply,
    show ∀ k, (Int.ofNat k).toNat = k from fun _ => rfl]
  ring

theorem lower (hs : WP.Stable g n) (d : Fin n → ℕ)
    (hd : ∑ i, d i ≠ WP.dimension g n) : weight g (List.ofFn d) = 0 := by
  unfold weight WP.weighted
  rw [geometricPsi_ofFn hs, actual_mixed_support hs _ _ (by simpa using hd), mul_zero]

private theorem factor (d : Fin n → ℕ) (L : Fin n → ℝ) (t : ℝ) :
    (∏ i, (t * L i) ^ (2 * d i) / ((4 : ℝ) ^ d i * (2 * d i + 1).factorial)) =
      t ^ (2 * ∑ i, d i) * (∏ i, L i ^ (2 * d i) / ((2 * d i + 1).factorial : ℝ)) /
        4 ^ (∑ i, d i) := by
  simp only [mul_pow, Finset.prod_div_distrib, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum]
  ring

private theorem scale (x : ℝ) {a b : ℕ} (hab : a < b) :
    Tendsto (fun t : ℝ => t ^ a * x / t ^ b) atTop (𝓝 0) := by
  have h := (tendsto_inv_atTop_zero.comp
    (tendsto_pow_atTop (α := ℝ) (n := b - a) (by omega))).mul_const x
  rw [zero_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  change (t ^ (b - a))⁻¹ * x = _
  conv_rhs => rw [← Nat.add_sub_of_le hab.le, pow_add]
  field_simp

theorem amplitude_limit (h : PhysicalApproximation) (hs : WP.Stable g n)
    (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) :
    Tendsto (fun t : ℝ =>
      (actualWPModuliMeasure g n (fun i => t * L i) Set.univ).toReal /
        t ^ (2 * WP.dimension g n)) atTop (𝓝 (amplitude g L)) := by
  let w (d : Fin n → ℕ) :=
    geometricBracket (physicalClasses h g n) d *
      (∏ i, L i ^ (2 * d i) / ((2 * d i + 1).factorial : ℝ)) / 4 ^ (∑ i, d i)
  let a (d : Fin n → ℕ) (t : ℝ) :=
    t ^ (2 * ∑ i, d i) * w d / t ^ (2 * WP.dimension g n)
  apply Tendsto.congr' (f₁ := fun t => ∑ d ∈ WP.degreeTuples g n, a d t)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [(volume_on_joint_atlas hs _ (physical_atlas h) _ _
      (h.total g n _ hs (fun i => mul_nonneg ht.le (hL i)))).2, Finset.sum_div]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [factor]
    unfold a w
    ring
  unfold amplitude
  refine tendsto_finsetSum _ fun d hd => ?_
  rcases ((WP.mem_degreeTuples_iff _ _ _).mp hd).lt_or_eq with hlt|he
  · rw [lower hs d hlt.ne, zero_mul]
    exact scale (w d) (Nat.mul_lt_mul_of_pos_left hlt (by decide))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  unfold a w
  rw [top h hs d he, he]
  field_simp

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
