import Papers.WP.Proof.Local.MarkedSpatialDiffusive

/-! Transfer the whole prefix estimate to the actual fixed-leaf law.
The loss from conditioning is at most quadratic in the size. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape

def scaleRoot (N : ℕ) := (N : ℝ) ^ ((1 : ℝ) / 64)

theorem scaleRoot_limit : Tendsto scaleRoot atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/64)).comp tendsto_natCast_atTop_atTop

theorem scaleRoot_pow (N j : ℕ) : (scaleRoot N)^j = (N : ℝ)^((j : ℝ)/64) := by
  rw [scaleRoot, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
  congr 1
  ring

theorem scaleRoot_size (N : ℕ) : (scaleRoot N)^64 = (N : ℝ) := by
  rw [scaleRoot_pow]
  norm_num

theorem scaleRoot_height (N : ℕ) : (scaleRoot N)^32 = Real.sqrt (N : ℝ) := by
  rw [scaleRoot_pow,Real.sqrt_eq_rpow]
  norm_num

theorem scaleRoot_error (N : ℕ) : (scaleRoot N)^18 = (N : ℝ) ^ ((9:ℝ)/32) := by
  rw [scaleRoot_pow]
  norm_num

theorem fixed_prefix_vanishes (r : ℕ) (K : ℝ) (hK : 0 ≤ K)
    (D : ℕ → ℕ) (hD : ∀ᶠ N in atTop, (D N : ℝ) ≤ K * Real.sqrt N) :
    Tendsto (fun N => (ChildLaw.conditionedChild N).real
      (ordinaryMarkedWordReadout ⁻¹' badPrefix r (D N)
        ((1 + K * momentConst r) * (N : ℝ) ^ ((9:ℝ)/32)))) atTop (𝓝 0) := by
  obtain ⟨c,hc,hC⟩ := originalHalfType_fixedSize_event_bound
  let A := (K+1) * (1 + K * momentConst r)
  have hm := momentConst_nonneg r
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hlim : Tendsto (fun N => (A / c) / (scaleRoot N)^65) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 65 ≠ 0) |>.comp scaleRoot_limit)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_
  filter_upwards [eventually_gt_atTop 0,hC,hD,scaleRoot_limit.eventually
    (moment_below_tail r K hK),scaleRoot_limit.eventually_gt_atTop 0] with N hn hN hd htail hb
  rw [← scaleRoot_height] at hd
  have ht := htail (D N) hd
  rw [scaleRoot_error,originalOrdinaryMarkedWordLaw,Measure.map_apply
    measurable_ordinaryMarkedWordReadout (Set.to_countable _).measurableSet] at ht
  rw [ChildLaw.conditionedChild_eq_fixedSize _ hn]
  apply (hN _ _ ENNReal.ofReal_ne_top ht).trans
  change (N : ℝ)^2 / c * (ENNReal.ofReal (A / scaleRoot N ^ 193)).toReal ≤ _
  rw [ENNReal.toReal_ofReal (by positivity),← scaleRoot_size N]
  exact le_of_eq (by field_simp)

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
