import Papers.WP.Proof.Local.MarkedSpatialPathBound

/-! Remove exceptional individual slots before applying the bounded test. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape

private def endWeight (F : Slot → ℝ≥0∞) : ℕ → MarkedSpatialShape → ℝ≥0∞
  | 0, .node m _ => ∑ i, F ⟨m,i⟩
  | n+1, .node _ q => ∑ i, endWeight F n (q i)

private theorem weight_endWeight (F : Slot → ℝ≥0∞) (d : ℕ) :
    weight (endWeight F d) = ∫⁻ z, F z ∂slotLaw := by
  induction d with
  | zero =>
    rw [weight_branch _ (fun m i _ => F ⟨m,i⟩) (fun m q => by rw [endWeight]),slotLaw_integral]
    have hc (c : ℝ≥0∞) : weight (fun _ => c) = c := by
      simpa only [weight_one,mul_one] using weight_mul c (fun _ => 1)
    simp only [hc,oneStep]
  | succ d ih =>
    rw [weight_branch _ (fun _ _ => endWeight F d) (fun m q => by rw [endWeight])]
    simp only [ih]
    symm
    conv_lhs => rw [← one_mul (∫⁻ z, F z ∂slotLaw),← oneStep_one,oneStep,
      ← ENNReal.tsum_mul_right]
    simp only [mul_assoc,Finset.sum_mul,one_mul]

private theorem Reaches.large_slot {s : MarkedSpatialShape} {p : List Slot}
    (hp : Reaches s p) {z : Slot} (hz : z ∈ p) (F : Slot → ℝ≥0∞) :
    ∃ j < p.length, F z ≤ endWeight F j s := by
  induction hp with
  | here => simp at hz
  | @next m q i p _ ih =>
    rcases List.mem_cons.mp hz with h|h
    · subst z
      refine ⟨0, by simp,?_⟩
      rw [endWeight]
      exact Finset.single_le_sum (f := fun j => F ⟨m,j⟩)
        (fun _ _ => bot_le) (Finset.mem_univ i)
    · obtain ⟨j,hj,he⟩ := ih h
      refine ⟨j+1,by simpa using hj,?_⟩
      rw [endWeight]
      exact he.trans (Finset.single_le_sum (f := fun i => endWeight F j (q i))
        (fun _ _ => bot_le) (Finset.mem_univ i))

theorem hit_large_slot (F : Slot → ℝ≥0∞) (d : ℕ) (a : ℝ≥0∞) :
    a * originalOrdinaryMarkedWordLaw (hit d (fun p => ∃ z ∈ p, a ≤ F z)) ≤
      d * (∫⁻ z, F z ∂slotLaw) := by
  let U (i : ℕ) := {w | a ≤ liftWeight (endWeight F i) w}
  have hU (i : ℕ) : a * originalOrdinaryMarkedWordLaw (U i) ≤ ∫⁻ z, F z ∂slotLaw := by
    rw [← weight_endWeight F i]
    exact mul_meas_ge_le_lintegral₀
      (measurable_of_countable (liftWeight (endWeight F i))).aemeasurable a
  have hh : hit d (fun p => ∃ z ∈ p, a ≤ F z) ⊆ ⋃ i ∈ Finset.range d, U i := by
    rintro w ⟨s,rfl,p,hp,rfl,z,hz,hF⟩
    obtain ⟨i,hi,ht⟩ := hp.large_slot hz F
    refine mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr hi,?_⟩
    change a ≤ liftWeight (endWeight F i) s.code
    rw [liftWeight_code]
    exact hF.trans ht
  refine le_trans (mul_le_mul' le_rfl ((measure_mono hh).trans
    (measure_biUnion_finset_le _ _))) ?_
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum (fun i _ => hU i)).trans (by simp)

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
