import Papers.WP.Proof.Local.ConformalWitness.RootSectors.PolarSectors

/-! Four genuinely connected radial sectors, with their exact pointwise
complement-of-rays cover; no convexity assumption on a circle arc. -/

noncomputable section
open Set Topology Metric

namespace WP.V5.Local.ConformalWitness.RootSectors

open WP.V5.Local.ConformalWitness.RibbonOrder

/-- The actual positive ray, including its original common vertex0. -/
def positiveRay (p : Circle) : Set ℂ := {z | ∃ t : ℝ, 0 ≤ t ∧ z = t • (p : ℂ)}

theorem mem_positiveRay_iff (p : Circle) (z : ℂ) (hz : z ≠ 0) :
    z ∈ positiveRay p ↔ unitDirection z hz = p := by
  constructor
  · rintro ⟨t, ht, he⟩
    have ht0 : t ≠ 0 := by
      intro ht0
      apply hz
      rw [he, ht0, zero_smul]
    have hn : ‖z‖ = t := by
      rw [he, norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs, abs_of_nonneg ht]
    have hg := unitDirection_graph z hz
    rw [hn] at hg
    exact Subtype.ext (smul_right_injective ℂ ht0 (hg.trans he))
  · intro hd
    exact ⟨‖z‖, norm_nonneg z, by rw [← hd]; exact (unitDirection_graph z hz).symm⟩

def fourIntervals (x y z : ℝ) : Fin 4 → Set ℝ := ![Iio x, Ioo x y, Ioo y z, Ioi z]

theorem fourIntervals_cover {x y z : ℝ} (hxy : x < y) (hyz : y < z) (u : ℝ) :
    (∃ i : Fin 4, u ∈ fourIntervals x y z i) ↔ u ≠ x ∧ u ≠ y ∧ u ≠ z := by
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · change u < x at hi
      exact ⟨ne_of_lt hi, ne_of_lt (hi.trans hxy), ne_of_lt ((hi.trans hxy).trans hyz)⟩
    · change x < u ∧ u < y at hi
      exact ⟨ne_of_gt hi.1, ne_of_lt hi.2, ne_of_lt (hi.2.trans hyz)⟩
    · change y < u ∧ u < z at hi
      exact ⟨ne_of_gt (hxy.trans hi.1), ne_of_gt hi.1, ne_of_lt hi.2⟩
    · change z < u at hi
      exact ⟨ne_of_gt ((hxy.trans hyz).trans hi), ne_of_gt (hyz.trans hi), ne_of_gt hi⟩
  · rintro ⟨hx, hy, hz⟩
    rcases lt_or_gt_of_ne hx with hux | hxu
    · exact ⟨0, hux⟩
    · rcases lt_or_gt_of_ne hy with huy | hyu
      · exact ⟨1, hxu, huy⟩
      · rcases lt_or_gt_of_ne hz with huz | hzu
        · exact ⟨2, hyu, huz⟩
        · exact ⟨3, hzu⟩

theorem fourIntervals_pathConnected {x y z : ℝ} (hxy : x < y) (hyz : y < z)
    (i : Fin 4) : IsPathConnected (fourIntervals x y z i) := by
  fin_cases i
  · exact (convex_Iio x).isPathConnected nonempty_Iio
  · exact (convex_Ioo x y).isPathConnected (nonempty_Ioo.mpr hxy)
  · exact (convex_Ioo y z).isPathConnected (nonempty_Ioo.mpr hyz)
  · exact (convex_Ioi z).isPathConnected nonempty_Ioi

/-- Literal four sectors in the original plane; coordinate cut points are
actual caller circle points, not an abstract four-way topological label. -/
def fourSectors (p : Circle) (r : ℝ) (q0 q1 q2 : PuncturedAt p) : Fin 4 → Set ℂ :=
  fun i => radialSector p r
    (fourIntervals (poleCoordinateHomeomorph p q0) (poleCoordinateHomeomorph p q1)
      (poleCoordinateHomeomorph p q2) i)

theorem fourSectors_pathConnected (p : Circle) {r : ℝ} (hr : 0 < r)
    (q0 q1 q2 : PuncturedAt p)
    (h01 : poleCoordinateHomeomorph p q0 < poleCoordinateHomeomorph p q1)
    (h12 : poleCoordinateHomeomorph p q1 < poleCoordinateHomeomorph p q2)
    (i : Fin 4) : IsPathConnected (fourSectors p r q0 q1 q2 i) :=
  radialSector_pathConnected p hr (fourIntervals_pathConnected h01 h12 i)

/-- Exact cover of the disk minus the four original rays. In particular no
extra point or connected component is dropped, including at radius0. -/
theorem fourSectors_cover (p : Circle) (r : ℝ) (q0 q1 q2 : PuncturedAt p)
    (h01 : poleCoordinateHomeomorph p q0 < poleCoordinateHomeomorph p q1)
    (h12 : poleCoordinateHomeomorph p q1 < poleCoordinateHomeomorph p q2) :
    (⋃ i : Fin 4, fourSectors p r q0 q1 q2 i) =
      ball (0 : ℂ) r \ (positiveRay p ∪ positiveRay q0.val ∪
        positiveRay q1.val ∪ positiveRay q2.val) := by
  ext z
  constructor
  · intro hm
    obtain ⟨i, hi⟩ := mem_iUnion.mp hm
    obtain ⟨hz, hr, hd, hJ⟩ := (mem_radialSector_iff p r _ z).mp hi
    have hn := (fourIntervals_cover h01 h12 (poleCoordinateHomeomorph p ⟨unitDirection z hz, hd⟩)).mp ⟨i, hJ⟩
    refine ⟨by simpa only [mem_ball, dist_zero_right] using hr, ?_⟩
    rintro (((hp | h0) | h1) | h2)
    · exact hd ((mem_positiveRay_iff p z hz).mp hp)
    · apply hn.1
      exact congrArg (poleCoordinateHomeomorph p)
        (Subtype.ext ((mem_positiveRay_iff q0.val z hz).mp h0))
    · apply hn.2.1
      exact congrArg (poleCoordinateHomeomorph p)
        (Subtype.ext ((mem_positiveRay_iff q1.val z hz).mp h1))
    · apply hn.2.2
      exact congrArg (poleCoordinateHomeomorph p)
        (Subtype.ext ((mem_positiveRay_iff q2.val z hz).mp h2))
  · rintro ⟨hr, hnot⟩
    have hz : z ≠ 0 := by
      intro he
      apply hnot
      exact Or.inl (Or.inl (Or.inl ⟨0, le_rfl, by simp [he]⟩))
    have hd : unitDirection z hz ≠ p := by
      intro he
      exact hnot (Or.inl (Or.inl (Or.inl ((mem_positiveRay_iff p z hz).mpr he))))
    let d : PuncturedAt p := ⟨unitDirection z hz, hd⟩
    have hne (q : PuncturedAt p) (hq : z ∉ positiveRay q.val) :
        poleCoordinateHomeomorph p d ≠ poleCoordinateHomeomorph p q := by
      intro he
      have hdq := congrArg Subtype.val ((poleCoordinateHomeomorph p).injective he)
      exact hq ((mem_positiveRay_iff q.val z hz).mpr hdq)
    have h0 : z ∉ positiveRay q0.val := fun h => hnot (Or.inl (Or.inl (Or.inr h)))
    have h1 : z ∉ positiveRay q1.val := fun h => hnot (Or.inl (Or.inr h))
    have h2 : z ∉ positiveRay q2.val := fun h => hnot (Or.inr h)
    obtain ⟨i, hi⟩ := (fourIntervals_cover h01 h12 (poleCoordinateHomeomorph p d)).mpr
      ⟨hne q0 h0, hne q1 h1, hne q2 h2⟩
    exact mem_iUnion.mpr ⟨i, (mem_radialSector_iff p r _ z).mpr
      ⟨hz, by simpa only [mem_ball, dist_zero_right] using hr, hd, hi⟩⟩


theorem radialSector_disjoint (p : Circle) (r : ℝ) {J K : Set ℝ} (hJK : Disjoint J K) :
    Disjoint (radialSector p r J) (radialSector p r K) := by
  apply disjoint_left.mpr
  intro z hzJ hzK
  obtain ⟨hz, _, hd, hJ⟩ := (mem_radialSector_iff p r J z).mp hzJ
  obtain ⟨_, _, _, hK⟩ := (mem_radialSector_iff p r K z).mp hzK
  exact disjoint_left.mp hJK hJ hK

theorem fourIntervals_pairwise {x y z : ℝ} (hxy : x < y) (hyz : y < z) :
    Pairwise (fun i j : Fin 4 => Disjoint (fourIntervals x y z i) (fourIntervals x y z j)) := by
  intro i j hij
  apply disjoint_left.mpr
  intro u hui huj
  fin_cases i <;> fin_cases j <;> dsimp [fourIntervals] at hui huj
  all_goals first | exact hij rfl | (simp only [mem_Iio, mem_Ioo, mem_Ioi] at hui huj; linarith)

theorem fourSectors_pairwise (p : Circle) (r : ℝ) (q0 q1 q2 : PuncturedAt p)
    (h01 : poleCoordinateHomeomorph p q0 < poleCoordinateHomeomorph p q1)
    (h12 : poleCoordinateHomeomorph p q1 < poleCoordinateHomeomorph p q2) :
    Pairwise (fun i j : Fin 4 => Disjoint (fourSectors p r q0 q1 q2 i)
      (fourSectors p r q0 q1 q2 j)) := by
  intro i j hij
  exact radialSector_disjoint p r (fourIntervals_pairwise h01 h12 hij)

end WP.V5.Local.ConformalWitness.RootSectors
