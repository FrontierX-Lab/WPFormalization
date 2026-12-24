import Papers.WP.Proof.Geometry.ActualChartConeTiling
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Connected

noncomputable section
open scoped Pointwise Topology
open Set Metric
open WP.Geometry.CircularSectors WP.Geometry.EuclideanConvexFan

namespace WP.Geometry.CornerCones

theorem cross_add_left (a b c : ℂ) : cross (a+b) c = cross a c + cross b c := by
  simp only [cross, Complex.add_re, Complex.add_im]
  ring

theorem positiveCone_cross_iff (a b x : ℂ) (hab : 0 < cross a b) :
    x ∈ positiveCone a b ↔ 0 ≤ cross a x ∧ 0 ≤ cross x b := by
  constructor
  · rintro ⟨s, t, hs, ht, rfl⟩
    simp only [cross_add_left, cross_add_right, cross_smul_left, cross_smul_right,
      EuclideanConvexFan.cross_self, mul_zero, zero_add, add_zero]
    exact ⟨mul_nonneg ht hab.le, mul_nonneg hs hab.le⟩
  · exact fun hx => mem_positiveCone_of_cross_nonneg a b x hab hx.1 hx.2

theorem isClosed_positiveCone (a b : ℂ) (hab : 0 < cross a b) :
    IsClosed (positiveCone a b) := by
  have he : positiveCone a b = {x | 0 ≤ cross a x} ∩ {x | 0 ≤ cross x b} := by
    ext x
    exact positiveCone_cross_iff a b x hab
  rw [he]
  apply IsClosed.inter
  · apply isClosed_le continuous_const
    unfold cross
    fun_prop
  · apply isClosed_le continuous_const
    unfold cross
    fun_prop

theorem convex_positiveCone (a b : ℂ) : Convex ℝ (positiveCone a b) := by
  rintro x ⟨s, t, hs, ht, rfl⟩ y ⟨u, v, hu, hv, rfl⟩ c d hc hd _
  refine ⟨c*s+d*u, c*t+d*v, by positivity, by positivity, ?_⟩
  rw [smul_add, smul_add, add_smul, add_smul, smul_smul, smul_smul, smul_smul, smul_smul]
  abel

theorem strict_cross_mem_interior_cone (a b x : ℂ) (hab : 0 < cross a b)
    (hax : 0 < cross a x) (hxb : 0 < cross x b) : x ∈ interior (positiveCone a b) := by
  let U : Set ℂ := {y | 0 < cross a y} ∩ {y | 0 < cross y b}
  have hU : IsOpen U := by
    apply IsOpen.inter
    · apply isOpen_lt continuous_const
      unfold cross
      fun_prop
    · apply isOpen_lt continuous_const
      unfold cross
      fun_prop
  exact interior_maximal (fun y hy =>
    (positiveCone_cross_iff a b y hab).mpr ⟨hy.1.le, hy.2.le⟩) hU ⟨hax, hxb⟩

theorem closure_interior_positiveCone (a b : ℂ) (hab : 0 < cross a b) :
    closure (interior (positiveCone a b)) = positiveCone a b := by
  have hi : a+b ∈ interior (positiveCone a b) := by
    apply strict_cross_mem_interior_cone a b (a+b) hab
    · simpa only [cross_add_right, EuclideanConvexFan.cross_self, zero_add] using hab
    · simpa only [cross_add_left, EuclideanConvexFan.cross_self, add_zero] using hab
  rw [(convex_positiveCone a b).closure_interior_eq_closure_of_nonempty_interior ⟨a+b, hi⟩,
    (isClosed_positiveCone a b hab).closure_eq]

/-- A nonzero boundary direction of a genuine pointed planar cone lies on one of its
actual positive generator rays, with a strictly positive coefficient. -/
theorem cone_noninterior_eq_generator (a b x : ℂ) (hab : 0 < cross a b)
    (hx : x ∈ positiveCone a b) (hni : x ∉ interior (positiveCone a b)) (hne : x ≠ 0) :
    (∃ r : ℝ, 0 < r ∧ x = r • a) ∨ ∃ r : ℝ, 0 < r ∧ x = r • b := by
  obtain ⟨s, t, hs, ht, he⟩ := hx
  have hn : ¬ (0 < s ∧ 0 < t) := by
    rintro ⟨hs', ht'⟩
    apply hni
    apply strict_cross_mem_interior_cone a b x hab
    · rw [he, cross_add_right, cross_smul_right, cross_smul_right,
        EuclideanConvexFan.cross_self, mul_zero, zero_add]
      exact mul_pos ht' hab
    · rw [he, cross_add_left, cross_smul_left, cross_smul_left,
        EuclideanConvexFan.cross_self, mul_zero, add_zero]
      exact mul_pos hs' hab
  by_cases hs0 : s=0
  · right
    have ht' : 0 < t := ht.lt_of_ne (by
      intro hh
      apply hne
      simp only [hs0, ← hh, zero_smul, add_zero] at he
      exact he)
    exact ⟨t, ht', by simpa only [hs0, zero_smul, zero_add] using he⟩
  · left
    have hs' : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
    have ht0 : t=0 := le_antisymm (le_of_not_gt (fun h => hn ⟨hs', h⟩)) ht
    exact ⟨s, hs', by simpa only [ht0, zero_smul, add_zero] using he⟩

/-- Shared nonzero directions of two full planar cones with disjoint interiors lie on
actual generator rays. No angular adjacency table is an assumption. -/
theorem shared_cone_direction_eq_generator (a b c d x : ℂ)
    (hab : 0 < cross a b) (hcd : 0 < cross c d)
    (hd : Disjoint (interior (positiveCone a b)) (interior (positiveCone c d)))
    (hx : x ∈ positiveCone a b ∩ positiveCone c d) (hne : x ≠ 0) :
    (∃ r : ℝ, 0 < r ∧ x = r • a) ∨ ∃ r : ℝ, 0 < r ∧ x = r • b := by
  apply cone_noninterior_eq_generator a b x hab hx.1 ?_ hne
  intro hi
  have hh := hd.closure_right isOpen_interior
  rw [closure_interior_positiveCone c d hcd] at hh
  exact Set.disjoint_left.mp hh hi hx.2

end WP.Geometry.CornerCones
