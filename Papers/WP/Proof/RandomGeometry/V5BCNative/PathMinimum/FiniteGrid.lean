import Papers.WP.Proof.RandomGeometry.V5BCNative.PathMinimum.Infimum
import Papers.WP.Proof.RandomGeometry.V5BCNative.OriginalSourceFCLT.IntegerScales

/-! Every original integer floor-label path contains exactly the finite
labels k=0,...,h. The h=0 convention is preserved. -/
noncomputable section
open MeasureTheory Set Filter
namespace WP.V5.Brownian.BC.PathMinimum
open WP.Probability WP.Probability.SpineClassicalProposal Common OriginalSourceFCLT

lemma floor_scale_le (h : ℕ) (t : Time) : ⌊(h : ℝ)*t.val⌋₊ ≤ h :=
  Nat.floor_le_of_le (by nlinarith [t.property.2])

lemma grid_time_exists (h k : ℕ) (hh : 0<h) (hk : k≤h) :
    ∃ t : Time, ⌊(h : ℝ)*t.val⌋₊=k := by
  have hp : (0 : ℝ)<h := Nat.cast_pos.mpr hh
  let t : Time := ⟨(k : ℝ)/h,by
    constructor
    · positivity
    · exact (div_le_one hp).mpr (Nat.cast_le.mpr hk)⟩
  refine ⟨t,?_⟩
  change ⌊(h : ℝ)*((k : ℝ)/h)⌋₊=k
  rw [mul_div_cancel₀ _ (ne_of_gt hp),Nat.floor_natCast]

lemma sourceLabelPath_range (h : ℕ) (hh : 0<h) (ω : Trajectory) :
    Set.range (sourceLabelPath h ω).val=
      {a | ∃ k≤h, a=trajectoryLabel ω k/Real.sqrt (h : ℝ)} := by
  ext a
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨⌊(h : ℝ)*t.val⌋₊,floor_scale_le h t,sourceLabelPath_val h ω t⟩
  · rintro ⟨k,hk,rfl⟩
    obtain ⟨t,ht⟩ := grid_time_exists h k hh hk
    refine ⟨t,?_⟩
    rw [sourceLabelPath_val,ht]

lemma sourceLabelPath_inf_ge_iff (h : ℕ) (ω : Trajectory) (a : ℝ) :
    a≤pathInf (sourceLabelPath h ω) ↔
      ∀ k≤h, a≤trajectoryLabel ω k/Real.sqrt (h : ℝ) := by
  cases h with
  | zero => simp [le_pathInf_iff,sourceLabelPath,trajectoryLabel]
  | succ n =>
    rw [le_pathInf_iff]
    constructor
    · intro h k hk
      obtain ⟨t,ht⟩ := grid_time_exists (n+1) k (Nat.succ_pos _) hk
      simpa only [sourceLabelPath_val,ht] using h t
    · intro h t
      rw [sourceLabelPath_val]
      exact h _ (floor_scale_le (n+1) t)

end WP.V5.Brownian.BC.PathMinimum
