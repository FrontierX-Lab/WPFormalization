import Papers.WP.Proof.Geometry.ActualPairedChordOrder

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology unitInterval

namespace WP.Geometry.HyperbolicGaussBonnet

/-- The TRUE projective reversal is an involution for any positive endpoint weights;
it is generally not the linear parameter 1-t. -/
theorem reverseChordWeight_involutive_unit (A B : ℝ) (hA : 0 < A) (hB : 0 < B) (t : I) :
    reverseChordWeight A B (reverseChordWeight A B (t : ℝ)) = t := by
  have hd := weightedChordDenom_pos A B hA hB t
  have hm := reverseChordWeight_mem A B hA hB t
  have hd2 := weightedChordDenom_pos A B hA hB ⟨reverseChordWeight A B t, hm⟩
  change 0 < (1 - reverseChordWeight A B t) * A + reverseChordWeight A B t * B at hd2
  dsimp only [reverseChordWeight] at hd2 ⊢
  field_simp [hd.ne', hd2.ne', hA.ne', hB.ne']
  ring_nf
  field_simp [hB.ne']

theorem continuous_reverseChordWeight_unit (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    Continuous (fun t : I => reverseChordWeight A B (t : ℝ)) := by
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro t
  exact (weightedChordDenom_pos A B hA hB t).ne'

/-- Actual continuous interval homeomorphism with the original positive rational formula. -/
def projectiveReverseInterval (A B : ℝ) (hA : 0 < A) (hB : 0 < B) : I ≃ₜ I where
  toFun t := ⟨reverseChordWeight A B t, reverseChordWeight_mem A B hA hB t⟩
  invFun t := ⟨reverseChordWeight A B t, reverseChordWeight_mem A B hA hB t⟩
  left_inv t := Subtype.ext (reverseChordWeight_involutive_unit A B hA hB t)
  right_inv t := Subtype.ext (reverseChordWeight_involutive_unit A B hA hB t)
  continuous_toFun := (continuous_reverseChordWeight_unit A B hA hB).subtype_mk _
  continuous_invFun := (continuous_reverseChordWeight_unit A B hA hB).subtype_mk _

lemma projectiveReverseInterval_apply (A B : ℝ) (hA : 0 < A) (hB : 0 < B) (t : I) :
    (projectiveReverseInterval A B hA hB t : ℝ) = reverseChordWeight A B t := rfl

theorem projectiveReverseInterval_strictAnti (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    StrictAnti (projectiveReverseInterval A B hA hB) := by
  intro s t hst
  exact reverseChordWeight_strictAnti A B hA hB hst

theorem projectiveReverseInterval_endpoints (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    projectiveReverseInterval A B hA hB 0 = 1 ∧ projectiveReverseInterval A B hA hB 1 = 0 := by
  constructor <;> apply Subtype.ext <;>
    simp [projectiveReverseInterval_apply, reverseChordWeight, hA.ne']

end WP.Geometry.HyperbolicGaussBonnet
