import Papers.WP.Proof.Analysis.Cohomology.ParametricIntervalSmooth
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

noncomputable section
namespace WP.Analysis.CompactPlanePrimitive
open MeasureTheory Set Metric
open scoped ContDiff Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The true anchored primitive vanishes on both tails when the original
compactly supported function has zero total integral. -/
theorem anchored_integral_zero_on_tails {f : ℝ → E} {R x : ℝ} (_hR : 0 ≤ R)
    (hvan : ∀ t, R ≤ |t| → f t=0) (htotal : (∫ t, f t)=0) (hx : R ≤ |x|) :
    (∫ t in -R..x, f t)=0 := by
  by_cases hlow : x ≤ -R
  · calc
      (∫ t in -R..x, f t) = ∫ t in -R..x, (0:E) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_ge hlow] at ht
        exact hvan t (by have := neg_le_abs t; linarith [ht.2])
      _ = 0 := by simp
  · have hhigh : R ≤ x := by
      by_contra hh
      have habs : |x| < R := abs_lt.mpr ⟨by linarith,lt_of_not_ge hh⟩
      linarith
    rw [intervalIntegral.integral_of_le (by linarith : -R ≤ x),
      ← integral_Icc_eq_integral_Ioc]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero,htotal]
    intro t ht
    simp only [mem_Icc,not_and_or,not_le] at ht
    rcases ht with ht|ht
    · exact hvan t (by have := neg_le_abs t; linarith)
    · exact hvan t (hhigh.trans (ht.le.trans (le_abs_self t)))

theorem hasCompactSupport_anchored_integral {f : ℝ → E} {R : ℝ} (hR : 0 ≤ R)
    (hvan : ∀ t, R ≤ |t| → f t=0) (htotal : (∫ t, f t)=0) :
    HasCompactSupport (fun x => ∫ t in -R..x, f t) := by
  apply HasCompactSupport.intro (isCompact_Icc : IsCompact (Icc (-R) R))
  intro x hx
  apply anchored_integral_zero_on_tails hR hvan htotal
  by_contra h
  have habs := lt_of_not_ge h
  exact hx ⟨(abs_lt.mp habs).1.le,(abs_lt.mp habs).2.le⟩

/-- Compact support of the horizontal primitive is proved from actual zero
fiber integrals and an actual rectangular support bound. -/
theorem hasCompactSupport_horizontal_primitive {h : ℝ × ℝ → E} {R : ℝ} (hR : 0 ≤ R)
    (hvan : ∀ p, R ≤ |p.1| ∨ R ≤ |p.2| → h p=0)
    (htotal : ∀ y, (∫ t, h (t,y))=0) :
    HasCompactSupport (fun p : ℝ × ℝ => ∫ t in -R..p.1, h (t,p.2)) := by
  apply HasCompactSupport.intro (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (-R) R ×ˢ Icc (-R) R))
  intro p hp
  by_cases hy : R ≤ |p.2|
  · have he : (fun t => h (t,p.2)) = 0 := funext fun t => hvan (t,p.2) (Or.inr hy)
    change intervalIntegral (fun t => h (t,p.2)) (-R) p.1 volume = 0
    rw [he]
    change (∫ _ in -R..p.1, (0:E))=0
    exact intervalIntegral.integral_zero
  · have hx : R ≤ |p.1| := by
      by_contra hx
      exact hp ⟨⟨(abs_lt.mp (lt_of_not_ge hx)).1.le,(abs_lt.mp (lt_of_not_ge hx)).2.le⟩,
        ⟨(abs_lt.mp (lt_of_not_ge hy)).1.le,(abs_lt.mp (lt_of_not_ge hy)).2.le⟩⟩
    exact anchored_integral_zero_on_tails hR (fun t ht => hvan (t,p.2) (Or.inl ht))
      (htotal p.2) hx

end WP.Analysis.CompactPlanePrimitive
