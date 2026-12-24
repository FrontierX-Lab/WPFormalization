import Papers.WP.Proof.Analysis.Painleve.CCH.ActualOriginalAdjacentPeriod
import Mathlib.Topology.Order.Compact

/-! A positive bound for the actual adjacent period, away from its unique
degenerate real parameter.  Real infima are asserted positive only on nonempty
cutoffs; the uniform positive bound also covers empty cutoffs vacuously. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Analysis.PainleveAdjacentPeriod
open Complex Set Filter Metric MeasureTheory
open PainleveCardano PainleveNativeElliptic PainleveOriginalSchwarz
open PainleveSchwarzMiddle PainleveGlobalPeriods PainleveUnboundedSchwarz
open PainleveGlobalUnivalence PainleveNote9FullDomain
open WP.Topology.JordanDisk
open scoped _root_.Topology

lemma originalCurve_one : (1 : ℂ) ∈ originalSchwarzCurve := by
  apply Or.inl
  norm_num [middleUpperSemicircle]

lemma globalOriginalSchwarz_ne_one {s : ℂ} (hs : 0 < s.im) : globalOriginalSchwarz s ≠ 1 := by
  have hd : globalOriginalSchwarz s ∈ boundedJordanDomain originalSchwarzCurve := by
    rw [← globalOriginalSchwarz_image]
    exact ⟨s, hs, rfl⟩
  change WP.Topology.PlanarJordanBridge.complexPlaneHomeomorph (globalOriginalSchwarz s) ∈
    Schoenflies.inside (WP.Topology.PlanarJordanBridge.complexPlaneHomeomorph ''
      originalSchwarzCurve) at hd
  intro he
  rw [he] at hd
  exact Schoenflies.inside_subset_compl hd ⟨1, originalCurve_one, rfl⟩

lemma realSchwarzBoundary_minus : realSchwarzBoundary (-4 / 3) = 1 := by
  rw [realBoundary_middle (by norm_num [middleClosed])]
  exact middleSchwarz_endpoints.1

lemma realSchwarzBoundary_eq_one_iff (x : ℝ) : realSchwarzBoundary x = 1 ↔ x = -4 / 3 := by
  rw [← realSchwarzBoundary_minus]
  exact realBoundary_injective.eq_iff

theorem closedUpperSchwarz_eq_one_iff {s : ℂ} (hs : s ∈ originalClosedDomain) :
    closedUpperSchwarz ⟨s, hs.1⟩ = 1 ↔ s = -4 / 3 := by
  by_cases hp : 0 < s.im
  · rw [closedUpperSchwarz_interior _ hp]
    constructor
    · intro he
      exact (globalOriginalSchwarz_ne_one hp he).elim
    · intro he
      have hh := congrArg Complex.im he
      norm_num at hh
      linarith
  · have hr := closedUpper_real ⟨s, hs.1⟩ hp
    change s = (s.re : ℂ) at hr
    simp only [closedUpperSchwarz, ite_eq_right hp]
    rw [realSchwarzBoundary_eq_one_iff]
    constructor
    · intro he
      rw [hr, he]
      norm_num
    · intro he
      rw [he]
      norm_num

/-- The only zero is the actual collapsed r2-to-r1 segment, not a PF assumption. -/
theorem actualAdjacentClosed_ne_zero_iff {s : ℂ} (hs : s ∈ originalClosedDomain) :
    actualAdjacentClosed s ≠ 0 ↔ s ≠ -4 / 3 := by
  rw [actualAdjacentClosed_formula hs.1, div_ne_zero_iff,
    mul_ne_zero_iff, and_iff_left (by norm_num : (2 : ℂ) ≠ 0),
    and_iff_right (originalJ_ne_zero_closed hs), sub_ne_zero]
  exact not_congr (by rw [eq_comm, closedUpperSchwarz_eq_one_iff hs])

theorem actualAdjacentClosed_minus : actualAdjacentClosed (-4 / 3) = 0 := by
  by_contra hn
  exact ((actualAdjacentClosed_ne_zero_iff (by norm_num [originalClosedDomain])).mp hn) rfl

theorem actualAdjacentClosed_zero_ne : actualAdjacentClosed 0 ≠ 0 :=
  (actualAdjacentClosed_ne_zero_iff (by norm_num [originalClosedDomain])).mpr (by norm_num)

theorem actualAdjacentPeriod_ne_zero {s : ℂ} (hs : s ∈ originalClosedDomain) (hp : 0 < s.im) :
    actualAdjacentPeriod s ≠ 0 := by
  rw [← actualAdjacentClosed_eq_integral hs hp]
  apply (actualAdjacentClosed_ne_zero_iff hs).mpr
  intro he
  have hi := congrArg Complex.im he
  norm_num at hi
  linarith

def adjacentCompactCutoff (e : ℝ) : Set ℂ :=
  originalClosedDomain ∩ {s | e ≤ ‖s + 4 / 3‖}

def adjacentStrictCutoff (e : ℝ) : Set ℂ :=
  originalClosedDomain ∩ {s | e < ‖s + 4 / 3‖}

def originalBeta1 (e : ℝ) : ℝ :=
  sInf ((fun s => ‖actualAdjacentClosed s‖) '' adjacentStrictCutoff e)

lemma adjacentCompactCutoff_compact (e : ℝ) : IsCompact (adjacentCompactCutoff e) :=
  originalClosedDomain_compact.inter_right
    (isClosed_le continuous_const ((continuous_id.add continuous_const).norm))

/-- This statement remains true when the cutoff is empty, with a vacuous bound. -/
theorem actualAdjacentPeriod_uniform_lower (e : ℝ) (he : 0 < e) :
    ∃ c : ℝ, 0 < c ∧ ∀ s ∈ originalClosedDomain,
      e ≤ ‖s + 4 / 3‖ → c ≤ ‖actualAdjacentClosed s‖ := by
  obtain ⟨c, hc, hb⟩ := (adjacentCompactCutoff_compact e).exists_forall_le'
    (actualAdjacentClosed_continuousOn.norm.mono inter_subset_left)
    (a := (0 : ℝ)) (by
      intro s hs
      apply norm_pos_iff.mpr
      apply (actualAdjacentClosed_ne_zero_iff hs.1).mpr
      intro hx
      have hh := hs.2
      rw [hx] at hh
      norm_num at hh
      linarith)
  exact ⟨c, hc, fun s hs he => hb s ⟨hs, he⟩⟩

theorem actualAdjacentPeriod_integral_uniform_lower (e : ℝ) (he : 0 < e) :
    ∃ c : ℝ, 0 < c ∧ ∀ s ∈ originalClosedDomain, 0 < s.im →
      e ≤ ‖s + 4 / 3‖ → c ≤ ‖actualAdjacentPeriod s‖ := by
  obtain ⟨c, hc, hb⟩ := actualAdjacentPeriod_uniform_lower e he
  refine ⟨c, hc, fun s hs hp hd => ?_⟩
  rw [← actualAdjacentClosed_eq_integral hs hp]
  exact hb s hs hd

theorem originalBeta1_pos_of_nonempty (e : ℝ) (he : 0 < e)
    (hne : (adjacentStrictCutoff e).Nonempty) : 0 < originalBeta1 e := by
  obtain ⟨c, hc, hb⟩ := actualAdjacentPeriod_uniform_lower e he
  apply hc.trans_le
  apply le_csInf (hne.image (fun s => ‖actualAdjacentClosed s‖))
  rintro y ⟨s, hs, rfl⟩
  exact hb s hs.1 hs.2.le

theorem adjacentStrictCutoff_nonempty_iff (e : ℝ) :
    (adjacentStrictCutoff e).Nonempty ↔ e < 79 / 12 := by
  constructor
  · rintro ⟨s, hs, he⟩
    calc
      e < ‖s + 4 / 3‖ := he
      _ ≤ ‖s‖ + ‖(4 / 3 : ℂ)‖ := norm_add_le _ _
      _ ≤ 21 / 4 + 4 / 3 := by norm_num; linarith [hs.2]
      _ = 79 / 12 := by norm_num
  · intro he
    refine ⟨(21 / 4 : ℂ), ?_, ?_⟩
    · norm_num [originalClosedDomain]
    · norm_num
      exact he

theorem originalBeta1_pos (e : ℝ) (he : 0 < e) (hr : e < 79 / 12) : 0 < originalBeta1 e :=
  originalBeta1_pos_of_nonempty e he ((adjacentStrictCutoff_nonempty_iff e).mpr hr)

theorem originalBeta1_eta1 (eta : ℝ) (he : 0 < eta) (hsmall : eta < 1 / 100) :
    0 < originalBeta1 eta ∧ 0 < originalBeta1 (eta / 2) := by
  exact ⟨originalBeta1_pos eta he (by linarith),
    originalBeta1_pos (eta / 2) (by positivity) (by linarith)⟩

theorem adjacentStrictCutoff_empty {e : ℝ} (he : 79 / 12 ≤ e) :
    adjacentStrictCutoff e = ∅ := by
  apply Set.not_nonempty_iff_eq_empty.mp
  rw [adjacentStrictCutoff_nonempty_iff]
  exact not_lt.mpr he

/-- For an empty cutoff, the unchanged real infimum has its genuine default zero. -/
theorem originalBeta1_empty {e : ℝ} (he : 79 / 12 ≤ e) : originalBeta1 e = 0 := by
  rw [originalBeta1, adjacentStrictCutoff_empty he, Set.image_empty, Real.sInf_empty]

end WP.Analysis.PainleveAdjacentPeriod
