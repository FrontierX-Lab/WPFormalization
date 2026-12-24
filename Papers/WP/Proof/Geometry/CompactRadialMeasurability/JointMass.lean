import Papers.WP.Proof.Geometry.CompactRadialMeasurability.ClosedBallBorel
import Mathlib.MeasureTheory.Measure.Continuity

/-! Actual joint class/radius Borel observables from countable rational radii.
No standard-Borel/Polish assumption on the compact GHP class is used. -/
noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory Filter
open scoped ENNReal Topology
namespace WP.V5.MeasuredGeometry.RadialClass

theorem closedBallMass_eq_iInf_rat (x : CompactGHP) (r : ℝ) :
    closedBallMass x r = ⨅ q : ℚ, if r < (q : ℝ) then closedBallMass x q else ∞ := by
  induction x using Quot.ind with
  | mk X =>
    have hn : Nonempty {q : ℚ // r < (q : ℝ)} := by
      obtain ⟨q,hq⟩ := exists_rat_gt r
      exact ⟨⟨q,hq⟩⟩
    have hform : X.measure (closedBall X.root r) =
        ⨅ q : {q : ℚ // r < (q : ℝ)}, X.measure (closedBall X.root (q.val : ℝ)) := by
      rw [← Monotone.measure_iInter]
      · congr 1
        ext y
        simp only [mem_closedBall, mem_iInter, Subtype.forall]
        exact le_iff_forall_lt_rat_imp_le
      · exact fun q q' h => closedBall_subset_closedBall (by exact_mod_cast h)
      · exact fun _ => isClosed_closedBall.nullMeasurableSet
      · obtain ⟨q,hq⟩ := exists_rat_gt r
        exact ⟨⟨q,hq⟩,measure_ne_top X.measure _⟩
    change X.measure (closedBall X.root r) =
      ⨅ q : ℚ, if r < (q : ℝ) then X.measure (closedBall X.root (q : ℝ)) else ∞
    apply le_antisymm
    · apply le_iInf
      intro q
      split_ifs with h
      · exact measure_mono (closedBall_subset_closedBall h.le)
      · exact le_top
    · rw [hform]
      apply le_iInf
      intro q
      exact (iInf_le (fun q : ℚ => if r < (q : ℝ) then
        X.measure (closedBall X.root (q : ℝ)) else ∞) q.val).trans_eq (ite_eq_left q.property)

theorem openBallMass_eq_iSup_rat (x : CompactGHP) (r : ℝ) :
    openBallMass x r = ⨆ q : ℚ, if (q : ℝ) < r then closedBallMass x q else 0 := by
  induction x using Quot.ind with
  | mk X =>
    have hn : Nonempty {q : ℚ // (q : ℝ) < r} := by
      obtain ⟨q,hq⟩ := exists_rat_lt r
      exact ⟨⟨q,hq⟩⟩
    have hform : X.measure (ball X.root r) =
        ⨆ q : {q : ℚ // (q : ℝ) < r}, X.measure (closedBall X.root (q.val : ℝ)) := by
      rw [← Monotone.measure_iUnion]
      · congr 1
        ext y
        simp only [mem_ball, mem_iUnion, mem_closedBall, Subtype.exists]
        constructor
        · intro hy
          obtain ⟨q,hq,hqr⟩ := exists_rat_btwn hy
          exact ⟨q,hqr,hq.le⟩
        · rintro ⟨q,hq,hy⟩
          exact hy.trans_lt hq
      · exact fun q q' h => closedBall_subset_closedBall (by exact_mod_cast h)
    change X.measure (ball X.root r) =
      ⨆ q : ℚ, if (q : ℝ) < r then X.measure (closedBall X.root (q : ℝ)) else 0
    apply le_antisymm
    · rw [hform]
      apply iSup_le
      intro q
      exact (show X.measure (closedBall X.root (q.val : ℝ)) =
        (if (q.val : ℝ) < r then X.measure (closedBall X.root (q.val : ℝ)) else 0) by
          rw [ite_eq_left q.property]).trans_le (le_iSup (fun q : ℚ => if (q : ℝ) < r then X.measure (closedBall X.root (q : ℝ)) else 0) q.val)
    · apply iSup_le
      intro q
      split_ifs with h
      · exact measure_mono (closedBall_subset_ball h)
      · exact bot_le

theorem measurable_joint_closedBallMass :
    Measurable (fun p : CompactGHP × ℝ => closedBallMass p.1 p.2) := by
  have hi : Measurable (fun p : CompactGHP × ℝ =>
      ⨅ q : ℚ, if p.2 < (q : ℝ) then closedBallMass p.1 q else ∞) := by
    apply Measurable.iInf
    intro q
    exact Measurable.ite (measurableSet_lt measurable_snd measurable_const)
      ((measurable_closedBallMass (q : ℝ)).comp measurable_fst) measurable_const
  convert hi using 1
  funext p
  exact closedBallMass_eq_iInf_rat p.1 p.2

theorem measurable_joint_openBallMass :
    Measurable (fun p : CompactGHP × ℝ => openBallMass p.1 p.2) := by
  have hi : Measurable (fun p : CompactGHP × ℝ =>
      ⨆ q : ℚ, if (q : ℝ) < p.2 then closedBallMass p.1 q else 0) := by
    apply Measurable.iSup
    intro q
    exact Measurable.ite (measurableSet_lt measurable_const measurable_snd)
      ((measurable_closedBallMass (q : ℝ)).comp measurable_fst) measurable_const
  convert hi using 1
  funext p
  exact openBallMass_eq_iSup_rat p.1 p.2

theorem measurable_joint_sphereMass :
    Measurable (fun p : CompactGHP × ℝ => sphereMass p.1 p.2) :=
  measurable_joint_closedBallMass.sub measurable_joint_openBallMass

end WP.V5.MeasuredGeometry.RadialClass
