import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicStrict.HeadCut
import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicIncidence.ActualPaired
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

/-! Exact local nonobtuse tests for the SAME native lambda lengths. These
are the elementary domain identities needed to compare original blob cells
with BC's published half-angle enumeration, not a coefficient-law Source. -/
noncomputable section
namespace WP.V5.Brownian.BC.CyclicReroot
open WP.V5.Brownian.BC.Geometry Common VertexRoot

theorem headNonobtuse_left_iff (ab : ℝ × ℝ) (hab : ab ∈ positiveAngleTriangle) :
    headNonobtuse ab 1 ↔ ab.1 ≤ Real.pi/2 := by
  have hr := (rotateAngles_positive_iff ab).mpr hab
  have hh := (rotateAngles_Nonobtuse_cycle ab hab 0).symm.trans
    (headNonobtuse_incoming_iff (rotateAngles ab) hr)
  change headNonobtuse ab 1 ↔ Real.pi/2 ≤ ab.2+(Real.pi-ab.1-ab.2) at hh
  exact hh.trans (by constructor <;> intro h <;> linarith)

theorem headNonobtuse_right_iff (ab : ℝ × ℝ) (hab : ab ∈ positiveAngleTriangle) :
    headNonobtuse ab 2 ↔ ab.2 ≤ Real.pi/2 := by
  have hr := (rotateAngles_positive_iff ab).mpr hab
  have hh := (rotateAngles_Nonobtuse_cycle ab hab 1).symm.trans
    (headNonobtuse_left_iff (rotateAngles ab) hr)
  exact hh

theorem headNotNonobtuse_incoming_iff (ab : ℝ × ℝ) (hab : ab ∈ positiveAngleTriangle) :
    ¬ headNonobtuse ab 0 ↔ ab.1+ab.2<Real.pi/2 := by
  rw [headNonobtuse_incoming_iff ab hab,not_le]

theorem incoming_obtuse_outgoing_nonobtuse (ab : ℝ × ℝ) (hab : ab ∈ positiveAngleTriangle)
    (h : ¬ headNonobtuse ab 0) : headNonobtuse ab 1 ∧ headNonobtuse ab 2 := by
  have hs := (headNotNonobtuse_incoming_iff ab hab).mp h
  exact ⟨(headNonobtuse_left_iff ab hab).mpr (by linarith [hab.2.1]),
    (headNonobtuse_right_iff ab hab).mpr (by linarith [hab.1])⟩

theorem left_edge_not_both_obtuse (ab cd : ℝ × ℝ)
    (hab : ab ∈ positiveAngleTriangle) (hcd : cd ∈ positiveAngleTriangle)
    (hdel : ab.1 < cd.1+cd.2) :
    ¬ (¬headNonobtuse ab 1 ∧ ¬headNonobtuse cd 0) := by
  rw [headNonobtuse_left_iff ab hab,not_le,headNotNonobtuse_incoming_iff cd hcd]
  rintro ⟨ha,hc⟩
  linarith

theorem right_edge_not_both_obtuse (ab cd : ℝ × ℝ)
    (hab : ab ∈ positiveAngleTriangle) (hcd : cd ∈ positiveAngleTriangle)
    (hdel : ab.2 < cd.1+cd.2) :
    ¬ (¬headNonobtuse ab 2 ∧ ¬headNonobtuse cd 0) := by
  rw [headNonobtuse_right_iff ab hab,not_le,headNotNonobtuse_incoming_iff cd hcd]
  rintro ⟨ha,hc⟩
  linarith

end WP.V5.Brownian.BC.CyclicReroot
