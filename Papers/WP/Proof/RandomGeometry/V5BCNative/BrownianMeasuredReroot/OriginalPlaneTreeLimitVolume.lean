import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeLimitSteps

/-! Comparing volumes along finite chains. The argument does not presume
that the two limiting pseudometrics have the same zero sets. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped Function unitInterval

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.LimitComparison

variable {A X : Type*} [PseudoMetricSpace X] {p : A → X} {K : Set A} {r : ℝ} {s t : A}

private theorem hit_level (h : SmallChain p K r s t) (hr : 0 < r)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ dist (p s) (p t)) :
    ∃ y ∈ K, a ≤ dist (p s) (p y) ∧ dist (p s) (p y) < a + r := by
  obtain ⟨N, g, h₀, hN, hK, hstep⟩ := h
  have hex : ∃ i, i ≤ N ∧ a ≤ dist (p s) (p (g i)) := ⟨N, le_rfl, hN.symm ▸ ha'⟩
  let i := Nat.find hex
  obtain ⟨hi, hl⟩ : i ≤ N ∧ a ≤ dist (p s) (p (g i)) := Nat.find_spec hex
  refine ⟨g i, hK i hi, hl, ?_⟩
  by_cases hi₀ : i = 0
  · rw [hi₀, h₀, dist_self]
    exact add_pos_of_nonneg_of_pos ha hr
  have hm : dist (p s) (p (g (i - 1))) < a := by
    by_contra! hle
    exact Nat.find_min hex (show i - 1 < i by omega) ⟨by omega, hle⟩
  have hs := hstep (i - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at hs
  exact (dist_triangle _ _ _).trans_lt (add_lt_add hm hs)

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace A] {μ : Measure A} [IsFiniteMeasure μ]

theorem volume_of_chain (h : SmallChain p K r s t) (hr : 0 < r)
    (hp : Measurable p) {c : ℝ}
    (hmin : ∀ y ∈ K, c ≤ μ.real (p ⁻¹' Metric.ball (p y) r))
    {U : Set A} (hU : ∀ y ∈ K, p ⁻¹' Metric.ball (p y) r ⊆ U)
    (m : ℕ) (hm : 3 * m * r ≤ dist (p s) (p t)) :
    (m : ℝ) * c ≤ μ.real U := by
  have hhit (i : Fin m) : ∃ y ∈ K, 3 * i.val * r ≤ dist (p s) (p y) ∧
      dist (p s) (p y) < 3 * i.val * r + r := by
    apply hit_level h hr (by positivity)
    exact le_trans (by gcongr; exact i.isLt.le) hm
  choose y hy hy₁ hy₂ using hhit
  let V (i : Fin m) := p ⁻¹' Metric.ball (p (y i)) r
  have sep (i j : Fin m) (hij : i < j) : Disjoint (V i) (V j) := by
    apply Set.disjoint_left.mpr
    intro x hx hx'
    change dist (p x) (p (y i)) < r at hx
    change dist (p x) (p (y j)) < r at hx'
    have hd := dist_triangle (p s) (p (y i)) (p (y j))
    have he := dist_triangle (p (y i)) (p x) (p (y j))
    rw [dist_comm (p (y i)) (p x)] at he
    have hij' : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from hij)
    linarith only [hd, he, hx, hx', hy₂ i, hy₁ j, mul_le_mul_of_nonneg_right hij' hr.le]
  have hdis : Pairwise (Disjoint on V) := by
    intro i j hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact sep i j hlt
    · exact (sep j i hgt).symm
  calc
    _ = ∑ _i : Fin m, c := by simp
    _ ≤ ∑ i, μ.real (V i) := Finset.sum_le_sum fun i _ => hmin _ (hy i)
    _ = μ.real (⋃ i, V i) :=
      (measureReal_iUnion_fintype hdis fun i => hp (Metric.isOpen_ball.measurableSet)).symm
    _ ≤ μ.real U := measureReal_mono (iUnion_subset fun i => hU _ (hy i))

theorem dist_le_of_chain_volume (h : SmallChain p K r s t) (hr : 0 < r)
    (hp : Measurable p) {c : ℝ} (hc : 0 < c)
    (hmin : ∀ y ∈ K, c ≤ μ.real (p ⁻¹' Metric.ball (p y) r))
    {U : Set A} (hU : ∀ y ∈ K, p ⁻¹' Metric.ball (p y) r ⊆ U) :
    dist (p s) (p t) ≤ 3 * (μ.real U / c + 1) * r := by
  let m := ⌊μ.real U / c⌋₊ + 1
  have hm : μ.real U / c < (m : ℝ) := by simpa [m] using Nat.lt_floor_add_one (μ.real U / c)
  have hm' : (m : ℝ) ≤ μ.real U / c + 1 := by
    simp only [m, Nat.cast_add, Nat.cast_one]
    exact add_le_add_left (Nat.floor_le (div_nonneg measureReal_nonneg hc.le)) _
  have hs : dist (p s) (p t) < 3 * m * r := by
    by_contra! hle
    exact (not_lt.mpr (volume_of_chain h hr hp hmin hU m hle)) ((div_lt_iff₀ hc).mp hm)
  exact hs.le.trans (by gcongr)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.LimitComparison
