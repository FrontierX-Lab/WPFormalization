import Papers.WP.Proof.Geometry.ActualCuspCutoff.BowditchFilledTriangulation
import Papers.WP.Proof.Geometry.ConformalMetricConstruction.NormalCoordinates.NormalAreaComparison
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Papers.WP.Proof.Local.PlanarSphereLayout
import Papers.WP.Proof.Geometry.ActualCuspCutoff.GoodVertexCutoff
import Papers.WP.Proof.Local.JointCuspPresmoothing
import Papers.WP.Proof.Local.JointCuspRadial
import Batteries.Tactic.OpenPrivate
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OriginalN1Cutoff
import Papers.WP.Proof.Geometry.HyperbolicCutoffSmoothing.QuotientRadialEnergy

/-! A uniform net on the actual metric space, using the normal Jacobi
bounds to compare ball volumes with absolute multiples of radius squared. -/

noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory
open scoped ENNReal Topology Manifold ContDiff Real

namespace WP.V5.Spectral.PlanarCutoffs.SphereNet
open WP.V5.MeasuredGeometry WP.V5.Geometry.ConformalNormal
open WP.V5.Geometry.ConformalNormal.MetricConstruction

theorem small_ball_area (X : ProperPointedMeasured) (g : SmoothRealization X)
    {K R : ℝ} (hR : 0 < R) (hK : 0 ≤ K) (hs : K * R ^ 2 ≤ 1 / 4)
    (hk : letI := g.charts
      ∀ i z, z ∈ (g.atlas.chart i).target → |localCurvature g.weight i z| ≤ K)
    (hi : letI := g.charts; ENNReal.ofReal R < globalInjectivityRadius g.weight)
    (p : X) :
    R ^ 2 ≤ X.measure.real (ball p R) ∧ X.measure.real (ball p R) ≤ 6 * R ^ 2 := by
  let _ := g.charts
  let _ := g.analytic
  obtain ⟨r, hr, hn⟩ := exists_original_normal_radius_gt g.weight p hi
  let m := pointWeight g.weight p
  have hm : 0 < m := pointWeight_pos _ _
  have hm' : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have hv (x : ℂ) (hx : x ∈ (tangentBall g.weight p R : Set ℂ)) :
      Real.sqrt m * ‖x‖ ≤ R :=
    ((mem_tangentBall_iff_physical_norm _ _ _ _).mp hx).le
  have h := original_normal_lintegral_comparison g.weight g.complete_geodesics g.smooth
    hn hR.le hr hK hs hk (tangentBall g.weight p R).isOpen.measurableSet hv (fun _ => 1)
  have he : (tangentBall g.weight p R : Set ℂ) = ball 0 (R / Real.sqrt m) := by
    ext x
    rw [mem_tangentBall_iff_physical_norm, mem_ball, dist_zero_right, lt_div_iff₀ hm', mul_comm]
  rw [original_exponential_image_eq_metric_ball X g p hn hR hr, ← g.area_eq, he] at h
  simp only [setLIntegral_const, one_mul, Complex.volume_ball] at h
  have h₁ := ENNReal.toReal_mono measure_ball_lt_top.ne h.1
  have h₂ := ENNReal.toReal_mono (by finiteness) h.2
  have hvol : (R / Real.sqrt m) ^ 2 = R ^ 2 / m := by
    rw [div_pow, Real.sq_sqrt hm.le]
  have hm₁ : 0 ≤ pointWeight g.weight p / 2 := div_nonneg hm.le (by norm_num)
  have hm₂ : 0 ≤ 3 / 2 * pointWeight g.weight p := mul_nonneg (by norm_num) hm.le
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hm₁, ENNReal.toReal_ofReal hm₂,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (div_pos hR hm').le, hvol,
    ENNReal.coe_toReal] at h₁ h₂
  change m / 2 * (R ^ 2 / m * π) ≤ X.measure.real (ball p R) at h₁
  change X.measure.real (ball p R) ≤ 3 / 2 * m * (R ^ 2 / m * π) at h₂
  constructor
  · refine le_trans ?_ h₁
    field_simp
    nlinarith [Real.pi_gt_three]
  refine h₂.trans ?_
  field_simp
  nlinarith [Real.pi_lt_four]

variable {X : Type*} [MetricSpace X] {δ : ℝ} {V : Type*}

/-- A separated and covering collection in the same physical metric. -/
def IsNet (δ : ℝ) (s : V → X) : Prop :=
  (∀ i j, i ≠ j → δ / 2 ≤ dist (s i) (s j)) ∧ (∀ x : X, ∃ i, dist x (s i) < δ)

theorem exists_net (X : Type*) [MetricSpace X] [CompactSpace X] (hδ : 0 < δ) :
    ∃ F : Finset X, IsNet δ (Subtype.val : F → X) := by
  classical
  obtain ⟨S, hs, hS⟩ := Metric.totallyBounded_iff.mp
    (isCompact_univ (X := X)).totallyBounded _ (half_pos hδ)
  let good (F : Finset X) := ∀ x ∈ F, ∀ y ∈ F, x ≠ y → δ / 2 ≤ dist x y
  let A := hs.toFinset.powerset.filter good
  have hA : ∅ ∈ A := by simp [A, good]
  obtain ⟨F, hF, hm⟩ := Finset.exists_max_image A Finset.card ⟨∅, hA⟩
  obtain ⟨hF', hgood⟩ := Finset.mem_filter.mp hF
  refine ⟨F, fun i j hij => hgood i.val i.property j.val j.property
    (fun he => hij (Subtype.ext he)), ?_⟩
  intro x
  obtain ⟨y, hy'⟩ := mem_iUnion.mp (hS (mem_univ x))
  obtain ⟨hy, hxy⟩ := mem_iUnion.mp hy'
  have hl := mem_ball.mp hxy
  by_contra! h
  have hfar (z : X) (hz : z ∈ F) : δ / 2 ≤ dist y z := by
    have hh : δ ≤ dist x y + dist y z := (h ⟨z, hz⟩).trans (dist_triangle x y z)
    linarith
  have hn : y ∉ F := fun h' => (h ⟨y, h'⟩).not_gt (hl.trans (half_lt_self hδ))
  have hin : insert y F ∈ A := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset
      (hs.mem_toFinset.mpr hy) (Finset.mem_powerset.mp hF')), ?_⟩
    intro v hv w hw hvw
    rcases Finset.mem_insert.mp hv with rfl | hv' <;>
      rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact (hvw rfl).elim
    · exact hfar _ hw'
    · rw [dist_comm]; exact hfar _ hv'
    · exact hgood _ hv' _ hw' hvw
  have hh := hm _ hin
  rw [Finset.card_insert_of_notMem hn] at hh
  omega

/-- Join all distinct centers less than four mesh radii apart. -/
def graph (δ : ℝ) (s : V → X) : SimpleGraph V where
  Adj i j := i ≠ j ∧ dist (s i) (s j) < 4 * δ
  symm := ⟨fun _ _ h => ⟨h.1.symm, (dist_comm _ _).trans_lt h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

section Measure

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ] {s : V → X}

private lemma packed_subfamily (hs : IsNet δ s)
    (hl : ∀ x, (δ / 4) ^ 2 ≤ μ.real (ball x (δ / 4))) (F : Finset V) {U : Set X}
    (hU : ∀ i ∈ F, ball (s i) (δ / 4) ⊆ U) :
    F.card * (δ / 4) ^ 2 ≤ μ.real U := by
  let B := fun i => ball (s i) (δ / 4)
  have hd : (↑F : Set V).PairwiseDisjoint B := by
    intro i _ j _ hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    have h := (hs.1 i j hij).trans (dist_triangle_left _ _ x)
    linarith [mem_ball.mp hx, mem_ball.mp hy]
  have hsub : (⋃ i ∈ F, B i) ⊆ U := iUnion_subset fun i => iUnion_subset (hU i)
  have h := measureReal_mono (μ := μ) hsub (measure_ne_top _ _)
  rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_ball) (fun _ _ => measure_ne_top _ _)]
    at h
  refine le_trans ?_ h
  simpa only [Finset.sum_const, nsmul_eq_mul] using
    (Finset.sum_le_sum (s := F) (fun i _ => hl (s i)))

theorem net_card_bound [Fintype V] (hs : IsNet δ s)
    (hl : ∀ x, (δ / 4) ^ 2 ≤ μ.real (ball x (δ / 4))) :
    (Fintype.card V : ℝ) * (δ / 4) ^ 2 ≤ μ.real univ := by
  simpa only [Finset.card_univ] using
    packed_subfamily hs hl Finset.univ (fun _ _ => subset_univ _)

open _root_.Classical in
theorem degree_bound [Fintype V] (hδ : 0 < δ) (hs : IsNet δ s)
    (hl : ∀ x, (δ / 4) ^ 2 ≤ μ.real (ball x (δ / 4)))
    (hu : ∀ x, μ.real (ball x (5 * δ)) ≤ 6 * (5 * δ) ^ 2) (i : V) :
    (graph δ s).degree i ≤ 2400 := by
  let G := graph δ s
  have hsub (j : V) (hj : j ∈ G.neighborFinset i) : ball (s j) (δ / 4) ⊆ ball (s i) (5 * δ) := by
    intro x hx
    have hh : dist (s i) (s j) < 4 * δ := ((G.mem_neighborFinset i j).mp hj).2
    apply mem_ball.mpr
    exact (dist_triangle_right _ _ (s j)).trans_lt (by linarith [mem_ball.mp hx])
  have h := (packed_subfamily hs hl _ hsub).trans (hu (s i))
  rw [G.card_neighborFinset_eq_degree] at h
  have hh : (G.degree i : ℝ) ≤ 2400 := by
    apply le_of_mul_le_mul_right _ (show 0 < δ ^ 2 by positivity)
    linarith
  exact_mod_cast hh

end Measure

private lemma graph_step {s : V → X} {i j : V} (h : dist (s i) (s j) < 4 * δ) :
    (graph δ s).edist i j ≤ 1 := by
  by_cases he : i = j
  · exact SimpleGraph.edist_le_one_iff_adj_or_eq.mpr (Or.inr he)
  exact SimpleGraph.edist_le_one_iff_adj_or_eq.mpr (Or.inl ⟨he, h⟩)

/-- A metric segment gives a uniformly short graph path by subdivision
and choice of nearest centers. The endpoint choices need not be unique. -/
theorem graph_distance {s : V → X} (hδ : 0 < δ) (hs : IsNet δ s)
    (hseg : ∀ x y : X, ∃ γ : ℝ → X, IsN1MinimizingSegment x y γ)
    {m : ℕ} (hm : 0 < m) {i j : V} (hd : dist (s i) (s j) ≤ m * δ) :
    (graph δ s).edist i j ≤ (m + 2 : ℕ) := by
  obtain ⟨γ, _, h0, h1, hγ⟩ := hseg (s i) (s j)
  choose u hu using fun k : ℕ => hs.2 (γ (k / (m : ℝ)))
  let G := graph δ s
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hmem (k : ℕ) (hk : k ≤ m) : (k : ℝ) / m ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hm').mpr (by exact_mod_cast hk)⟩
  have hstep (k : ℕ) (hk : k + 1 ≤ m) : G.edist (u k) (u (k + 1)) ≤ 1 := by
    have hh := hγ _ (hmem k (by omega)) _ (hmem _ hk)
    rw [show (k : ℝ) / m - ((k + 1 : ℕ) : ℝ) / m = -(1 / m) by
      push_cast; ring, abs_neg, abs_of_pos (by positivity)] at hh
    have hlen : dist (s i) (s j) * (1 / m : ℝ) ≤ δ := by
      rw [← mul_div_assoc, mul_one, div_le_iff₀ hm', mul_comm δ]
      exact hd
    apply graph_step
    have h₁ := hu k
    have h₂ := hu (k + 1)
    refine (dist_triangle_left _ _ (γ (k / (m : ℝ)))).trans_lt ?_
    linarith [dist_triangle (γ (k / (m : ℝ))) (γ ((k + 1 : ℕ) / (m : ℝ))) (s (u (k + 1)))]
  have hpath (k : ℕ) (hk : k ≤ m) : G.edist i (u k) ≤ k + (1 : ℕ∞) := by
    induction k with
    | zero =>
      have h := hu 0
      rw [Nat.cast_zero, zero_div, h0] at h
      simpa only [Nat.cast_zero, zero_add] using
        (graph_step (s := s) (i := i) (j := u 0) (δ := δ) (by linarith))
    | succ k ih =>
      refine SimpleGraph.edist_triangle.trans
        ((add_le_add (ih (by omega)) (hstep k hk)).trans_eq ?_)
      simp
  have hj := hu m
  rw [div_self hm'.ne', h1, dist_comm] at hj
  have hlast : G.edist (u m) j ≤ 1 := graph_step (by linarith)
  exact SimpleGraph.edist_triangle.trans ((add_le_add (hpath m le_rfl) hlast).trans_eq
    (by push_cast; ring))

section Puncture

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  [Fintype V] [Nonempty V] {s : V → X}

private lemma sample_budget (δ : ℝ) (hδ : 0 < δ) {N : ℕ} (hN : 200000000 < (N : ℝ)) :
    2401 * (N + 1 : ℝ) * (6 * (3 * (5 * δ / N)) ^ 2) < (δ / 4) ^ 2 := by
  have hn : 0 < (N : ℝ) := by linarith
  field_simp
  nlinarith [mul_lt_mul_of_pos_right hN hn]

open _root_.Classical in
/-- Choose the pole after fixing all subdivisions. At most a constant
times N points per vertex are tested, each requiring an excluded ball
whose area is of order one over N squared. -/
theorem puncture_for_subdivisions (hδ : 0 < δ) (hs : IsNet δ s) {N : ℕ}
    (hN : 200000000 < (N : ℝ))
    (hl : ∀ x, (δ / 4) ^ 2 ≤ μ.real (ball x (δ / 4)))
    (hu : ∀ x, μ.real (ball x (3 * (5 * δ / N))) ≤ 6 * (3 * (5 * δ / N)) ^ 2)
    (hd : ∀ i, (graph δ s).degree i ≤ 2400)
    (P : V → V → ℕ → X) :
    ∃ c : X, ∀ i j, (graph δ s).Adj i j ∨ j = i → ∀ k, k ≤ N →
      3 * (5 * δ / N) ≤ dist c (P i j k) := by
  let G := graph δ s
  let D (i) := insert i (G.neighborFinset i)
  let r := 3 * (5 * δ / N)
  let A (i j : V) := ⋃ k ∈ Finset.range (N + 1), ball (P i j k) r
  let B (i : V) := ⋃ j ∈ D i, A i j
  have ha (i j) : μ.real (A i j) ≤ (N + 1 : ℝ) * (6 * r ^ 2) := by
    apply (measureReal_biUnion_finset_le _ _).trans
    have h := Finset.sum_le_card_nsmul (Finset.range (N + 1))
      (fun k => μ.real (ball (P i j k) r)) (6 * r ^ 2) (fun k _ => hu _)
    simpa only [nsmul_eq_mul, Finset.card_range, Nat.cast_add, Nat.cast_one] using h
  have hb (i) : μ.real (B i) ≤ 2401 * (N + 1 : ℝ) * (6 * r ^ 2) := by
    have hD : (D i).card ≤ 2401 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (hd i) 1)
    apply (measureReal_biUnion_finset_le _ _).trans
    refine (Finset.sum_le_card_nsmul _ _ _ (fun j _ => ha i j)).trans ?_
    rw [nsmul_eq_mul, mul_assoc (2401 : ℝ)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hD) (by positivity)
  have hsmall : μ.real (⋃ i, B i) < μ.real univ := by
    refine lt_of_lt_of_le ?_ (net_card_bound hs hl)
    refine lt_of_le_of_lt (measureReal_iUnion_fintype_le _) ?_
    refine lt_of_le_of_lt (Finset.sum_le_card_nsmul _ _ _ (fun i _ => hb i)) ?_
    rw [Finset.card_univ, nsmul_eq_mul]
    exact mul_lt_mul_of_pos_left (sample_budget δ hδ hN) (by positivity)
  obtain ⟨c, _, hc⟩ := Set.not_subset.mp (show ¬(univ : Set X) ⊆ ⋃ i, B i from
    fun h => hsmall.not_ge (measureReal_mono h (measure_ne_top _ _)))
  refine ⟨c, ?_⟩
  intro i j hij k hk
  have hj : j ∈ D i := Finset.mem_insert.mpr
    (hij.symm.imp_right (G.mem_neighborFinset i j).mpr)
  exact le_of_not_gt fun h => hc (mem_iUnion.mpr ⟨i,
    mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hj, mem_iUnion.mpr ⟨k,
      mem_iUnion.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk), mem_ball.mpr h⟩⟩⟩⟩⟩)

end Puncture

end WP.V5.Spectral.PlanarCutoffs.SphereNet

end

/-! Link the metric net directly to the finite resistance theorem by choosing
a pole off the samples on all short geodesic edges simultaneously. -/

noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory
open scoped ENNReal Topology Manifold ContDiff Real

namespace WP.V5.Spectral.PlanarCutoffs.SphereNet
open WP.V5.MeasuredGeometry WP.V5.Geometry.ConformalNormal

variable {X V : Type*} [MetricSpace X] {s : V → X} {δ : ℝ}

private lemma chain_ratio {r B : ℝ} (hB : 1 ≤ B) (hr : 6 * r ≤ δ / 2)
    (hs : IsNet δ s) {N : ℕ} (i j p : V) (hip : i ≠ p) (γ : ℕ → X)
    (h₀ : γ 0 = s i) (hN : γ N = s j)
    (hγ : ∀ k < N, dist (γ (k + 1)) (γ k) < r)
    (f : X → ℂ) (hstep : ∀ k < N, ∀ y, dist y (γ k) < r →
      ∀ x : V, 3 * r ≤ dist (s x) (γ k) →
      dist (f y) (f (γ k)) ≤ B * dist (f (s x)) (f (γ k))) :
    dist (f (s i)) (f (s j)) ≤ (B + 1) ^ N * dist (f (s i)) (f (s p)) := by
  let d := dist (f (s i)) (f (s p))
  have hd : 0 ≤ d := dist_nonneg
  have h : ∀ k ≤ N, dist (f (s i)) (f (γ k)) + d ≤ (B + 1) ^ k * d := by
    intro k hk
    induction k with
    | zero => simp [h₀]
    | succ k ih =>
      have he : dist (f (γ (k + 1))) (f (γ k)) ≤ B * (dist (f (s i)) (f (γ k)) + d) := by
        have h₁ := hstep k hk _ (hγ k hk)
        by_cases ha : 3 * r ≤ dist (s i) (γ k)
        · exact (h₁ i ha).trans (mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_right hd) (by linarith))
        have hb : 3 * r ≤ dist (s p) (γ k) := by
          linarith [hs.1 i p hip, dist_triangle_right (s i) (s p) (γ k)]
        refine (h₁ p hb).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
        unfold d
        linarith [dist_triangle_left (f (s p)) (f (γ k)) (f (s i))]
      have hh := mul_le_mul_of_nonneg_left (ih (by omega)) (show 0 ≤ B + 1 by linarith)
      rw [pow_succ]
      linarith [dist_triangle_right (f (s i)) (f (γ (k + 1))) (f (γ k))]
  have hk := h N le_rfl
  rw [hN] at hk
  exact (le_add_of_nonneg_right hd).trans hk

open _root_.Classical in
private lemma choose_samples [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] [Fintype V] [Nonempty V] (hδ : 0 < δ) (hs : IsNet δ s) {N : ℕ}
    (hN : 200000000 < (N : ℝ))
    (hl : ∀ x, (δ / 4) ^ 2 ≤ μ.real (ball x (δ / 4)))
    (hu : ∀ x, μ.real (ball x (3 * (5 * δ / N))) ≤ 6 * (3 * (5 * δ / N)) ^ 2)
    (hd : ∀ i, (graph δ s).degree i ≤ 2400)
    (hseg : ∀ x y : X, ∃ γ : ℝ → X, IsN1MinimizingSegment x y γ) :
    ∃ c : X, (∀ i, s i ≠ c) ∧ ∀ i j, (graph δ s).Adj i j →
      ∃ γ : ℕ → X, γ 0 = s i ∧ γ N = s j ∧
        (∀ k < N, 3 * (5 * δ / N) ≤ dist c (γ k)) ∧
        (∀ k < N, dist (γ (k + 1)) (γ k) < 5 * δ / N) := by
  choose Γ hΓ using hseg
  let P (i j : V) (k : ℕ) := Γ (s i) (s j) (k / (N : ℝ))
  have hh : 0 < (N : ℝ) := by linarith
  obtain ⟨c, hc⟩ := puncture_for_subdivisions hδ hs hN hl hu hd P
  have h₀ (i j) : P i j 0 = s i := by
    simpa only [P, Nat.cast_zero, zero_div] using (hΓ (s i) (s j)).2.1
  refine ⟨c, ?_, ?_⟩
  · intro i hi
    have h := hc i i (.inr rfl) 0 (Nat.zero_le _)
    rw [h₀, hi, dist_self] at h
    exact (show 0 < 3 * (5 * δ / N) by positivity).not_ge h
  intro i j hij
  refine ⟨P i j, h₀ i j, ?_, fun k hk => hc i j (.inl hij) k hk.le, ?_⟩
  · simpa only [P, div_self hh.ne'] using (hΓ (s i) (s j)).2.2.1
  intro k hk
  have hm (m : ℕ) (h : m ≤ N) : (m : ℝ) / N ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hh).mpr (by exact_mod_cast h)⟩
  have h := (hΓ (s i) (s j)).2.2.2 _ (hm _ hk) _ (hm k hk.le)
  unfold P
  rw [h, show ((k + 1 : ℕ) : ℝ) / N - (k : ℝ) / N = 1 / N by push_cast; ring,
    abs_of_pos (by positivity), ← mul_div_assoc, mul_one, div_lt_div_iff_of_pos_right hh]
  linarith [hij.2]

open LocalDistortion SupportedPoints
open private nearest_radius from Papers.WP.Proof.Local.PlanarSphereLayout

/-- The small-scale area estimates needed by every net below. -/
def BallBounds (Y : ProperPointedMeasured) (δ : ℝ) : Prop :=
  ∀ x : Y, ∀ r : ℝ, 0 < r → r ≤ 5 * δ →
    r ^ 2 ≤ Y.measure.real (ball x r) ∧ Y.measure.real (ball x r) ≤ 6 * r ^ 2

theorem ball_bounds (Y : ProperPointedMeasured) (g : SmoothRealization Y)
    {K : ℝ} (hK : 0 ≤ K) (hsize : K * (5 * δ) ^ 2 ≤ 1 / 4)
    (hk : letI := g.charts
      ∀ i z, z ∈ (g.atlas.chart i).target → |localCurvature g.weight i z| ≤ K)
    (hi : letI := g.charts; ENNReal.ofReal (5 * δ) < globalInjectivityRadius g.weight) :
    BallBounds Y δ := by
  intro x r hr hr'
  have hsq : K * r ^ 2 ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (by nlinarith : r ^ 2 ≤ (5 * δ) ^ 2) hK).trans hsize
  exact small_ball_area Y g hr hK hsq hk ((ENNReal.ofReal_le_ofReal hr').trans_lt hi) x

open _root_.Classical in
/-- Uniform resistance for the distance graph of any net of the selected
small radius. The graph need not be planar. -/
theorem sphere_net_resistance_count (K δ : ℝ) (hK : 0 ≤ K) (hδ : 0 < δ)
    (hsize : K * (5 * δ) ^ 2 ≤ 1 / 4) :
    ∃ a : ℝ, 0 < a ∧ ∀ (Y : ProperPointedMeasured) (g : SmoothRealization Y),
      CompactSpace Y → Nonempty (Y ≃ₜ WP.Topology.StandardOrientable.model 0 0) →
      (letI := g.charts
       ∀ i z, z ∈ (g.atlas.chart i).target → |localCurvature g.weight i z| ≤ K) →
      (letI := g.charts; ENNReal.ofReal (5 * δ) < globalInjectivityRadius g.weight) →
      (∀ x y : Y, ∃ γ : ℝ → Y, IsN1MinimizingSegment x y γ) →
      ∀ (V : Type) [Fintype V] (s : V → Y), IsNet δ s → ∀ u : ℝ, 1 ≤ u →
      ((resistanceFailureVertices (graph δ s) a u).card : ℝ≥0∞) ≤
        ENNReal.ofReal (a⁻¹ * resistanceFailureRate u) * (Fintype.card V : ℝ≥0∞) := by
  obtain ⟨B, hB, hstep⟩ := sphere_chart_local_bound
  obtain ⟨N, hN⟩ := exists_nat_gt (200000000 : ℝ)
  have hN' : 0 < (N : ℝ) := by linarith
  let r := 5 * δ / N
  have hr : 0 < r := div_pos (by positivity) hN'
  have hsmall : 6 * r ≤ δ / 2 := by
    unfold r
    field_simp
    linarith
  have hb : 2 * r ≤ 5 * δ := by linarith
  have hsize' := (mul_le_mul_of_nonneg_left
    (by nlinarith : (2 * r) ^ 2 ≤ (5 * δ) ^ 2) hK).trans hsize
  obtain ⟨a, ha, hcount⟩ := resistance_count_of_layout 2400 ((B + 1) ^ N)
    (pow_pos (by linarith) _)
  refine ⟨a, ha, ?_⟩
  intro Y g hcompact hsph hk hi hseg V _inst s hs
  let _ := g.charts
  have hvol := ball_bounds Y g hK hsize hk hi
  have hlow (x) := (hvol x (δ / 4) (by positivity) (by linarith)).1
  have hd := degree_bound hδ hs hlow (fun x => (hvol x _ (by positivity) le_rfl).2)
  refine hcount _ _ ?_ hd
  let _ : Nonempty V := (hs.2 Y.root).nonempty
  obtain ⟨c, hc, hpath⟩ := choose_samples hδ hs hN hlow
    (fun x => (hvol x (3 * r) (by positivity) (by linarith)).2) hd hseg
  obtain ⟨f, hf⟩ := exists_punctured_chart g hsph c
  have hI := (ENNReal.ofReal_le_ofReal (by linarith : 3 * r ≤ 5 * δ)).trans_lt hi
  have hcmp := hstep Y g c f hf K r hK hr hsize' hk hI
  have hinj : Function.Injective (f ∘ s) := by
    intro i j he
    have h : s i = s j := hf.1 (hc i) (hc j) he
    by_contra hij
    have hl := hs.1 i j hij
    rw [h, dist_self] at hl
    linarith
  refine ⟨f ∘ s, nearest_radius hinj ?_⟩
  intro i j p hij hip
  obtain ⟨γ, h₀, h₁, hgood, hγ⟩ := hpath i j hij
  exact chain_ratio hB hsmall hs i j p hip γ h₀ h₁ hγ f
    (fun k hk y hy x hx => hcmp _ _ _ (hc x) (hgood k hk) hx hy)

end WP.V5.Spectral.PlanarCutoffs.SphereNet

end

/-! Extend a discrete cutoff by normalized distance weights. The local
squared Lipschitz constants are charged to energies of incident edges. -/

noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory Finset
open scoped ENNReal

namespace WP.V5.Spectral.PlanarCutoffs.SphereNet

variable {X V : Type*} [MetricSpace X] [Fintype V] {s : V → X} {δ : ℝ}

private def weight (δ : ℝ) (s : V → X) (x : X) (i : V) : ℝ := max (2 * δ - dist x (s i)) 0

private def den (δ : ℝ) (s : V → X) (x : X) : ℝ := ∑ i, weight δ s x i

private def average (δ : ℝ) (s : V → X) (f : V → ℝ) (x : X) : ℝ :=
  (∑ i, weight δ s x i * f i) / den δ s x

omit [Fintype V] in
private lemma weight_nn (x : X) (i : V) : 0 ≤ weight δ s x i := le_max_right _ _

omit [Fintype V] in
private lemma weight_lip (x y : X) (i : V) :
    |weight δ s x i - weight δ s y i| ≤ dist x y := by
  apply (abs_max_sub_max_le_abs _ _ _).trans
  rw [sub_sub_sub_cancel_left]
  exact abs_dist_sub_le y x _ |>.trans_eq (dist_comm y x)

omit [Fintype V] in
private lemma weight_close {x : X} {i : V} (h : weight δ s x i ≠ 0) :
    dist x (s i) < 2 * δ := lt_of_not_ge fun hh => h (max_eq_right (sub_nonpos.mpr hh))

private lemma den_lower (hs : IsNet δ s) (x : X) : δ < den δ s x := by
  obtain ⟨i, hi⟩ := hs.2 x
  have h : δ < weight δ s x i := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  exact h.trans_le (single_le_sum (fun j _ => weight_nn x j) (mem_univ i))

private lemma avg_eq (hδ : 0 < δ) (hs : IsNet δ s) (f : V → ℝ) (x : X) :
    average δ s f x * den δ s x = ∑ i, weight δ s x i * f i :=
  div_mul_cancel₀ _ (hδ.trans (den_lower hs x)).ne'

private lemma average_const (hδ : 0 < δ) (hs : IsNet δ s) (f : V → ℝ) (x : X) (c : ℝ)
    (h : ∀ i, dist x (s i) < 2 * δ → f i = c) : average δ s f x = c := by
  apply mul_right_cancel₀ (hδ.trans (den_lower hs x)).ne'
  rw [avg_eq hδ hs, mul_comm c, den, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : weight δ s x i = 0
  · simp [hi]
  rw [h i (weight_close hi)]

private lemma avg_sub_mul (hδ : 0 < δ) (hs : IsNet δ s) (f : V → ℝ) (x : X) (c : ℝ) :
    (average δ s f x - c) * den δ s x = ∑ i, weight δ s x i * (f i - c) := by
  rw [sub_mul, avg_eq hδ hs, mul_comm c, den, sum_mul, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => (mul_sub _ _ _).symm

private lemma avg_range (hδ : 0 < δ) (hs : IsNet δ s) (f : V → ℝ)
    (hf : ∀ i, f i ∈ Icc (0 : ℝ) 1) (x : X) : average δ s f x ∈ Icc (0 : ℝ) 1 := by
  have hx := hδ.trans (den_lower hs x)
  constructor
  · exact div_nonneg (sum_nonneg (fun i _ => mul_nonneg (weight_nn _ i) (hf i).1)) hx.le
  exact (div_le_one hx).mpr (sum_le_sum (fun i _ =>
    mul_le_of_le_one_right (weight_nn _ i) (hf i).2))

private lemma avg_dist (hδ : 0 < δ) (hs : IsNet δ s) (f : V → ℝ)
    (F : Finset V) (x y : X) (hx : ∀ i, dist x (s i) < 2 * δ → i ∈ F)
    (hy : ∀ i, dist y (s i) < 2 * δ → i ∈ F) (c r : ℝ)
    (hf : ∀ i ∈ F, |f i - c| ≤ r) :
    dist (average δ s f x) (average δ s f y) ≤ F.card * 2 * r / δ * dist x y := by
  have hden := hδ.trans (den_lower hs y)
  have hh : |average δ s f y - c| ≤ r := by
    apply le_of_mul_le_mul_right _ hden
    rw [← abs_of_pos hden, ← abs_mul, abs_of_pos hden, avg_sub_mul hδ hs]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_comm r, den, sum_mul]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : weight δ s y i = 0
    · simp [hi]
    rw [abs_mul, abs_of_nonneg (weight_nn _ _)]
    exact mul_le_mul_of_nonneg_left (hf i (hy i (weight_close hi))) (weight_nn _ _)
  let a := average δ s f y
  let E (i : V) := (weight δ s x i - weight δ s y i) * (f i - a)
  have he : (average δ s f x - a) * den δ s x = ∑ i ∈ F, E i := by
    rw [sum_subset (subset_univ F) (by
      intro i _ hi
      have hx' : weight δ s x i = 0 := by_contra fun h => hi (hx i (weight_close h))
      have hy' : weight δ s y i = 0 := by_contra fun h => hi (hy i (weight_close h))
      simp [E, hx', hy'])]
    simp only [E, sub_mul, sum_sub_distrib, ← avg_sub_mul hδ hs]
    simp [a]
  have he' (i : V) (hi : i ∈ F) : |E i| ≤ dist x y * (2 * r) := by
    have h : |f i - a| ≤ 2 * r := by
      rw [two_mul]
      have hh' : |a - c| ≤ r := hh
      linarith [abs_sub_le (f i) c a, hf i hi, abs_sub_comm c a]
    unfold E
    rw [abs_mul]
    exact mul_le_mul (weight_lip _ _ i) h (abs_nonneg _) dist_nonneg
  have hh' := (abs_sum_le_sum_abs E F).trans (sum_le_card_nsmul _ _ _ he')
  rw [← he, abs_mul, abs_of_pos (hδ.trans (den_lower hs x)), nsmul_eq_mul] at hh'
  rw [Real.dist_eq, div_mul_eq_mul_div, le_div_iff₀ hδ]
  have hu := (mul_le_mul_of_nonneg_left (den_lower hs x).le
    (abs_nonneg (average δ s f x - a))).trans hh'
  exact hu.trans_eq (by ring)

open _root_.Classical in
private def charge (G : SimpleGraph V) (f : V → ℝ) (i : V) : ℝ :=
  ∑ e ∈ G.edgeFinset, if i ∈ e then edgeEnergy f e else 0

private lemma charge_nn (G : SimpleGraph V) (f : V → ℝ) (i : V) : 0 ≤ charge G f i := by
  apply sum_nonneg
  intro e _
  split
  · exact edge_energy_nonneg _ _
  · rfl

private lemma charge_bound {G : SimpleGraph V} (f : V → ℝ) {i j : V}
    (h : G.Adj i j ∨ j = i) : |f j - f i| ≤ Real.sqrt (charge G f i) := by
  classical
  rcases h with h | rfl
  · apply Real.le_sqrt_of_sq_le
    rw [sq_abs, sub_sq_comm]
    have he : s(i, j) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr (G.mem_edgeSet.mpr h)
    let E (e : Sym2 V) := if i ∈ e then edgeEnergy f e else 0
    have hp : ∀ e ∈ G.edgeFinset, 0 ≤ E e := by
      intro e _
      unfold E
      split
      · exact edge_energy_nonneg _ _
      · rfl
    simpa only [E, Sym2.mem_mk_left, ↓reduceIte, edgeEnergy_mk, charge] using single_le_sum hp he
  simp

private lemma total_charge (G : SimpleGraph V) (f : V → ℝ) :
    ∑ i, charge G f i = 2 * graphEnergy G f := by
  classical
  unfold charge graphEnergy
  rw [sum_comm, mul_sum]
  refine sum_congr rfl ?_
  intro e he
  induction e using Sym2.inductionOn with
  | _ i j =>
    have h : i ≠ j := (G.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he)).ne
    rw [← sum_filter, show univ.filter (fun k => k ∈ s(i, j)) = {i, j} by
      ext x; simp [Sym2.mem_iff]]
    simp [h, two_mul]

open _root_.Classical in
private lemma local_bound (hδ : 0 < δ) (hs : IsNet δ s) (f : V → ℝ)
    (hd : ∀ i, (graph δ s).degree i ≤ 2400) (i : V) (x y : X)
    (hx : x ∈ ball (s i) δ) (hy : y ∈ ball (s i) δ) :
    dist (average δ s f x) (average δ s f y) ≤
      (4802 / δ * Real.sqrt (charge (graph δ s) f i)) * dist x y := by
  let G := graph δ s
  let D := insert i (G.neighborFinset i)
  have hD : D.card ≤ 2401 := (card_insert_le _ _).trans (Nat.add_le_add_right (hd i) 1)
  have hmem (a : X) (ha : a ∈ ball (s i) δ) (j : V) (hj : dist a (s j) < 2 * δ) : j ∈ D := by
    apply mem_insert.mpr
    by_cases he : j = i
    · exact Or.inl he
    exact Or.inr ((G.mem_neighborFinset _ _).mpr ⟨Ne.symm he,
      (dist_triangle_left _ _ a).trans_lt (by linarith [mem_ball.mp ha])⟩)
  have hl := avg_dist hδ hs f D x y (hmem x hx) (hmem y hy) (f i)
    (Real.sqrt (charge G f i))
    (fun j hj => charge_bound f ((mem_insert.mp hj).symm.imp_left
      (fun hh => (G.mem_neighborFinset i j).mp hh)))
  refine hl.trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hδ]
  have hD' : (D.card : ℝ) ≤ 2401 := by exact_mod_cast hD
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

open _root_.Classical in
/-- A continuous interpolation with controlled support, local constants,
and a global Lipschitz bound. -/
theorem interpolate (hδ : 0 < δ) (hs : IsNet δ s) (f : V → ℝ)
    (hf : ∀ i, f i ∈ Icc (0 : ℝ) 1) (hd : ∀ i, (graph δ s).degree i ≤ 2400) :
    ∃ (F : X → ℝ) (L : NNReal) (K : V → NNReal),
      LipschitzWith L F ∧ (∀ x, F x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x c, (∀ i, dist x (s i) < 2 * δ → f i = c) → F x = c) ∧
      (∀ i, LipschitzOnWith (K i) F (ball (s i) δ)) ∧
      ∑ i, (K i : ℝ) ^ 2 = (4802 / δ) ^ 2 * (2 * graphEnergy (graph δ s) f) := by
  let L : NNReal := ⟨(Fintype.card V : ℝ) * 2 * 1 / δ, by positivity⟩
  let K (i : V) : NNReal := ⟨4802 / δ * Real.sqrt (charge (graph δ s) f i), by positivity⟩
  refine ⟨average δ s f, L, K, ?_, avg_range hδ hs f hf, average_const hδ hs f, ?_, ?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    have hh (i : V) : |f i - 0| ≤ 1 := by
      rw [sub_zero, abs_of_nonneg (hf i).1]
      exact (hf i).2
    exact avg_dist hδ hs f univ x y (fun i _ => mem_univ i) (fun i _ => mem_univ i)
      0 1 (fun i _ => hh i)
  · exact fun i => lipschitzOnWith_iff_dist_le_mul.mpr
      (fun x hx y hy => local_bound hδ hs f hd i x y hx hy)
  rw [← total_charge, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  change (4802 / δ * Real.sqrt (charge (graph δ s) f i)) ^ 2 = _
  rw [mul_pow, Real.sq_sqrt (charge_nn _ _ _)]

open _root_.Classical in
private lemma graph_ball (G : SimpleGraph V) (hd : ∀ i, G.degree i ≤ 2400) (k : ℕ) (i : V) :
    ∃ F : Finset V, F.card ≤ 2401 ^ k ∧ ∀ j, G.edist j i ≤ (k : ℕ∞) → j ∈ F := by
  induction k with
  | zero =>
    refine ⟨{i}, by simp, ?_⟩
    intro j h
    rw [Finset.mem_singleton, ← SimpleGraph.edist_eq_zero_iff (G := G)]
    exact le_antisymm (by simpa using h) (zero_le)
  | succ k ih =>
    obtain ⟨F, hF, ha⟩ := ih
    let D (x) := insert x (G.neighborFinset x)
    have hD (x) : (D x).card ≤ 2401 := (card_insert_le _ _).trans (Nat.add_le_add_right (hd x) 1)
    refine ⟨F.biUnion D, ?_, ?_⟩
    · apply card_biUnion_le.trans
      refine (sum_le_card_nsmul _ _ _ (fun x _ => hD x)).trans ?_
      rw [smul_eq_mul, pow_succ]
      exact Nat.mul_le_mul_right _ hF
    intro j hj
    obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top
      (ne_top_of_le_ne_top (ENat.natCast_lt_top _).ne hj)
    have hlen : p.length ≤ k + 1 := by exact_mod_cast hp.trans_le hj
    cases p with
    | nil =>
      exact mem_biUnion.mpr ⟨_, ha _ (by simp), mem_insert_self _ _⟩
    | @cons x y z h q =>
      rw [SimpleGraph.Walk.length_cons] at hlen
      have hq := (SimpleGraph.edist_le q).trans
        (show (q.length : ℕ∞) ≤ k by exact_mod_cast Nat.le_of_succ_le_succ hlen)
      exact mem_biUnion.mpr ⟨_, ha _ hq, mem_insert.mpr
        (Or.inr ((G.mem_neighborFinset _ _).mpr h.symm))⟩

open _root_.Classical in
/-- Finite-radius mass bound via a bounded-degree neighborhood. No global
curvature comparison is required outside the chosen normal balls. -/
theorem ball_growth [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (hδ : 0 < δ) (hs : IsNet δ s) (hd : ∀ i, (graph δ s).degree i ≤ 2400)
    (hu : ∀ x, μ.real (ball x δ) ≤ 6 * δ ^ 2)
    (hseg : ∀ x y : X, ∃ γ : ℝ → X, IsN1MinimizingSegment x y γ)
    (R : ℝ) {m : ℕ} (hm : 0 < m) (hR : R + 2 * δ ≤ m * δ) (x : X) :
    μ.real (ball x R) ≤ (2401 : ℝ) ^ (m + 2) * (6 * δ ^ 2) := by
  obtain ⟨i, hi⟩ := hs.2 x
  obtain ⟨F, hF, hmem⟩ := graph_ball (graph δ s) hd (m + 2) i
  have hsub : ball x R ⊆ ⋃ j ∈ F, ball (s j) δ := by
    intro y hy
    obtain ⟨j, hj⟩ := hs.2 y
    have h : dist (s j) (s i) ≤ m * δ := by
      have hl := mem_ball.mp hy
      linarith [dist_triangle_left (s j) (s i) y, dist_triangle y x (s i)]
    exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr
      ⟨hmem j (graph_distance hδ hs hseg hm h), mem_ball.mpr hj⟩⟩
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  refine (sum_le_card_nsmul _ _ _ (fun j _ => hu (s j))).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hF) (by positivity)

end WP.V5.Spectral.PlanarCutoffs.SphereNet

end

/-! Transfer the energy and support of a graph cutoff on a covering net
to the original, unmodified orbit surface. -/

noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory Filter
open scoped ENNReal UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.PlanarCutoffs.SphereNet
open WP.V5.Geometry.ConformalNormal.MetricConstruction
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Spectral.ModifiedArea WP.V5.Spectral.ShortCollarSelection
open WP.V5.Spectral.CuspAngularNorm WP.V5.Spectral.SourceCuspFilling WP.V5.Spectral.CuspRelative
open WP.V5.Geometry.ConformalNormal WP.V5.MeasuredGeometry
open WP.V5.Stage1.FermiCollar.ClassicalTargets

private lemma sum_energy (δ M c u : ℝ) (hM : 0 ≤ M)
    {V : Type*} [Fintype V] (K : V → NNReal) (a : V → ℝ≥0∞)
    (ha : ∀ i, a i ≤ ENNReal.ofReal M)
    (hK : ∑ i, (K i : ℝ) ^ 2 ≤ (4802 / δ) ^ 2 * (2 * ((4 / c) / Real.log u))) :
    (∑ i, ENNReal.ofReal (2 * (K i : ℝ) ^ 2) * a i) ≤
      ENNReal.ofReal ((2 * M * (4802 / δ) ^ 2 * (2 * (4 / c))) / Real.log u) := by
  refine le_trans (b := ∑ i, ENNReal.ofReal (2 * M * (K i : ℝ) ^ 2)) ?_ ?_
  · refine Finset.sum_le_sum fun i _ => ?_
    refine (mul_le_mul' le_rfl (ha i)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity), ← Finset.mul_sum]
  exact ENNReal.ofReal_le_ofReal
    ((mul_le_mul_of_nonneg_left hK (by positivity : 0 ≤ 2 * M)).trans_eq (by ring))

private lemma support_cost (M c u : ℝ) (hM : 0 ≤ M)
    (b d : ℕ) (hb : (b : ℝ) ≤ c⁻¹ * u) :
    (b : ℝ≥0∞) * (ENNReal.ofReal M + d * ENNReal.ofReal capCircumference) ≤
    ENNReal.ofReal ((M + d * capCircumference) / c * u) := by
  have hp : 0 ≤ M + d * capCircumference := by positivity [capCircumference_pos]
  have he : ENNReal.ofReal (M + d * capCircumference) =
      ENNReal.ofReal M + d * ENNReal.ofReal capCircumference := by
    rw [ENNReal.ofReal_add hM (mul_nonneg (Nat.cast_nonneg _) capCircumference_pos.le),
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [← he, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hb hp).trans_eq (by ring))

variable {Γ : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Γ n)
local instance netDiscrete : DiscreteTopology C.lift.group := C.discrete
local instance netFree : IsCancelSMul C.lift.group ℍ := C.free
local instance netMeas : MeasurableSpace (FilledPoint C.lift.group) := borel _
local instance netBorel : BorelSpace (FilledPoint C.lift.group) := ⟨rfl⟩

set_option maxHeartbeats 1800000 in
-- The old measure lives on the quotient while the metric net lives on the filling.
open _root_.Classical in
/-- Graph resistance on a covering net suffices for a pre-smoothing cutoff.
The graph data and the analytic estimates refer to the very same support. -/
theorem good_net_cutoff {V : Type*} [Fintype V] (root : FilledPoint C.lift.group)
    (s : V → FilledPoint C.lift.group) (δ M c : ℝ) (hδ : 0 < δ) (hM : 0 ≤ M)
    (hc : 0 < c) (m d : ℕ) (ρ : V) (S : Set (OrbitSurface C.lift.group)) :
    let X := sourcePointed C root
    letI : MetricSpace X := X.metric
    let G := graph (X := X) δ s
    IsNet (X := X) δ s → (∀ i, G.degree i ≤ 2400) →
    (∀ i, areaMeasure (actualWeight C) (ball (α := X) (s i) (2 * δ)) ≤ ENNReal.ofReal M) →
    (∀ i, (oldSupportCusps C (ball (α := X) (s i) (2 * δ))).card ≤ d) →
    (∀ q ∈ S, ∀ i, dist (α := X) (oldPoint C.lift.group q) (s i) < 2 * δ →
      G.edist ρ i ≤ m) →
    ∀ u : ℝ, 0 < Real.log u → 4 * (m : ℝ) ≤ c * Real.log u → ∀ B : Finset V,
      (B.card : ℝ) ≤ c⁻¹ * u →
      ENNReal.ofReal (c * Real.log u) ≤ effectiveResistance G ρ B →
      ∃ φ : OrbitSurface C.lift.group → ℝ, Continuous φ ∧
        (∀ q, φ q ∈ Icc (0 : ℝ) 1) ∧ (∀ q ∈ S, φ q = 1) ∧
        MemLp (fun q => (φ q : ℂ)) 2 (OrbitSurface.area C.lift.group) ∧
        weakEnergy C.lift.group (fun q => (φ q : ℂ)) ≤
          ENNReal.ofReal ((2 * M * (4802 / δ) ^ 2 * (2 * (4 / c))) / Real.log u) ∧
        OrbitSurface.area C.lift.group {q | φ q ≠ 0} ≤
          ENNReal.ofReal ((M + d * capCircumference) / c * u) := by
  intro X G hs hd ha hcount hS u hlog hbudget B hB hres
  let _ : MetricSpace X := X.metric
  obtain ⟨f, hf, hsupp, hplateau, he⟩ :=
    resistance_graph_plateau_of_log_budget m c u hc hlog hbudget G ρ B hres
  obtain ⟨F, L, K, hF, hunit, hconst, hlocal, hl⟩ := interpolate (X := X) hδ hs f hf hd
  let φ : OrbitSurface C.lift.group → ℝ := F ∘ oldPoint C.lift.group
  have hφ : Continuous φ := hF.continuous.comp (continuous_oldPoint C.lift.group)
  have : IsFiniteMeasure (OrbitSurface.area C.lift.group) :=
    ⟨lt_top_iff_ne_top.mpr (source_actual_area_finite C)⟩
  refine ⟨φ, hφ, fun q => hunit _, ?_, ?_, ?_, ?_⟩
  · intro q hq
    exact hconst _ 1 fun i hi => hplateau i (hS q hq i hi)
  · apply MemLp.of_bound (Complex.continuous_ofReal.comp hφ).aestronglyMeasurable 1
    refine Eventually.of_forall fun q => ?_
    have h : φ q ∈ Icc (0 : ℝ) 1 := hunit _
    change ‖(φ q : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h.1]
    exact h.2
  · have hcover : ∀ᵐ p ∂areaMeasure (actualWeight C), ∃ i, p ∈ ball (α := X) (s i) δ :=
      Eventually.of_forall fun p => (hs.2 p).imp fun i hi => mem_ball.mpr hi
    refine (filled_piecewise_lipschitz_old_weak_energy C root F L hF
      (fun i => ball (α := X) (s i) δ) K (fun _ => isOpen_ball) hlocal hcover).trans ?_
    apply sum_energy δ M c u hM K _
    · intro i
      exact (measure_mono (ball_subset_ball (by linarith : δ ≤ 2 * δ))).trans (ha i)
    rw [hl]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by norm_num)) (sq_nonneg _)
  let T := {x : X | F x ≠ 0}
  have ht : MeasurableSet T := (isClosed_eq hF.continuous continuous_const).measurableSet.compl
  have hsub : T ⊆ ⋃ i ∈ B, ball (α := X) (s i) (2 * δ) := by
    intro x hx
    by_contra h
    apply hx
    refine hconst _ 0 fun i hi => hsupp i ?_
    exact fun hmem => h (mem_iUnion₂.mpr ⟨i, hmem, mem_ball.mpr hi⟩)
  have hh := old_support_area_le_face_count C B (fun i => ball (α := X) (s i) (2 * δ))
    T ht hsub M d (fun i _ => ha i) (fun i _ => hcount i)
  rw [oldFilledMeasure, Measure.map_apply (continuous_oldPoint C.lift.group).measurable ht] at hh
  exact hh.trans (support_cost M c u hM _ d hB)

end WP.V5.Spectral.PlanarCutoffs.SphereNet

end

/-! Intrinsic pre-smoothing from normal balls on the filled sphere.
The construction uses a covering net with the induced distance graph. -/

noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory Filter
open scoped ENNReal UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Spectral.PlanarCutoffs
open WP.V5.Geometry.ConformalNormal.MetricConstruction
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Spectral.ModifiedArea WP.V5.Spectral.ShortCollarSelection
open WP.V5.Spectral.CuspAngularNorm WP.V5.Spectral.SourceCuspFilling WP.V5.Spectral.CuspRelative
open WP.V5.Geometry.ConformalNormal WP.V5.MeasuredGeometry
open WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Spectral.ModifiedLocalModels WP.V5.Spectral.UniformInjectivity
open SphereNet

open _root_.Classical in
private def NetBounds (δ c : ℝ) : Prop :=
  ∀ (Γ : SurfaceGroup) (n : ℕ) (C : LabelledCuspGeometry Γ n)
    (root : FilledPoint C.lift.group), let X := sourcePointed C root
    let _ : MetricSpace X := X.metric
    CompactSpace X ∧
    (∀ x y : X, ∃ γ : ℝ → X, IsN1MinimizingSegment x y γ) ∧
    (∀ x : X, ∀ r : ℝ, 0 < r → r ≤ 5 * δ →
      r ^ 2 ≤ X.measure.real (ball x r) ∧ X.measure.real (ball x r) ≤ 6 * r ^ 2) ∧
    (Nonempty (X ≃ₜ WP.Topology.StandardOrientable.model 0 0) →
      ∀ (V : Type) [Fintype V] (s : V → X), IsNet δ s → ∀ u : ℝ, 1 ≤ u →
      ((resistanceFailureVertices (graph δ s) c u).card : ℝ≥0∞) ≤
        ENNReal.ofReal (c⁻¹ * resistanceFailureRate u) * (Fintype.card V : ℝ≥0∞))

private lemma small_radius (K ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ 5 * δ < ε ∧ K * (5 * δ) ^ 2 ≤ 1 / 4 := by
  have h₀ : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  have h₁ : ∀ᶠ δ : ℝ in 𝓝[>] 0, 5 * δ < ε :=
    (show Continuous (fun δ : ℝ => 5 * δ) by fun_prop).continuousAt.continuousWithinAt
      (gt_mem_nhds (by simpa using hε : 5 * (0 : ℝ) < ε))
  have h₂ : ∀ᶠ δ : ℝ in 𝓝[>] 0, K * (5 * δ) ^ 2 < 1 / 4 :=
    (show Continuous (fun δ : ℝ => K * (5 * δ) ^ 2) by fun_prop).continuousAt.continuousWithinAt
      (gt_mem_nhds (by norm_num : K * (5 * (0 : ℝ)) ^ 2 < 1 / 4))
  obtain ⟨δ, hδ, hδ₁, hδ₂⟩ := (h₀.and (h₁.and h₂)).exists
  exact ⟨δ, hδ, hδ₁, hδ₂.le⟩

open _root_.Classical in
/-- For every old-surface neighborhood radius, one graph on a finite
subset of the actual filling gives the volume, assignment, resistance
count, support and weak energy estimates simultaneously. -/
def NetPresmoothing (R : ℝ) : Prop :=
  ∃ (δ P c u₀ E Q : ℝ) (dc : ℕ), 0 < P ∧ 0 < c ∧ 1 < u₀ ∧ 0 < E ∧ 0 ≤ Q ∧
    ∀ (Γ : SurfaceGroup) (n : ℕ) (C : LabelledCuspGeometry Γ n),
    letI := C.discrete
    letI := C.free
    letI : MeasurableSpace (FilledPoint C.lift.group) := borel _
    ∀ root : FilledPoint C.lift.group,
      let X := sourcePointed C root
      letI : MetricSpace X := X.metric
      ∃ F : Finset X,
      let G := SphereNet.graph δ (Subtype.val : F → X)
      (Fintype.card F : ℝ≥0∞) ≤ ENNReal.ofReal P * areaMeasure (actualWeight C) univ ∧
      (Nonempty (X ≃ₜ WP.Topology.StandardOrientable.model 0 0) → ∀ u : ℝ, 1 ≤ u →
        ((resistanceFailureVertices G c u).card : ℝ≥0∞) ≤
          ENNReal.ofReal (c⁻¹ * resistanceFailureRate u) * (Fintype.card F : ℝ≥0∞)) ∧
      ∃ assign : Fin n → F,
        (∀ v, ((Finset.univ : Finset (Fin n)).filter (fun j => assign j = v)).card ≤ dc) ∧
        ∀ (j : Fin n) (u : ℝ), u₀ ≤ u → ∀ B : Finset F,
          (B.card : ℝ) ≤ c⁻¹ * u →
          ENNReal.ofReal (c * Real.log u) ≤ effectiveResistance G (assign j) B →
          ∃ φ : OrbitSurface C.lift.group → ℝ, Continuous φ ∧
            (∀ q, φ q ∈ Icc (0 : ℝ) 1) ∧
            (∀ q, infDist q (closure (cuspRegion C.lift.group normInnerCut
              (C.atlas.generator (C.labels j)))) ≤ R → φ q = 1) ∧
            MemLp (fun q => (φ q : ℂ)) 2 (OrbitSurface.area C.lift.group) ∧
            weakEnergy C.lift.group (fun q => (φ q : ℂ)) ≤ ENNReal.ofReal (E / Real.log u) ∧
            OrbitSurface.area C.lift.group {q | φ q ≠ 0} ≤ ENNReal.ofReal (Q * u)

open _root_.Classical in
private def MarkedPresmoothing (R δ c : ℝ) : Prop :=
  ∃ (P u₀ E Q : ℝ) (dc : ℕ), 0 < P ∧ 1 < u₀ ∧ 0 < E ∧ 0 ≤ Q ∧
    ∀ (Γ : SurfaceGroup) (n : ℕ) (C : LabelledCuspGeometry Γ n),
    letI := C.discrete
    letI := C.free
    letI : MeasurableSpace (FilledPoint C.lift.group) := borel _
    ∀ root : FilledPoint C.lift.group,
      let X := sourcePointed C root
      letI : MetricSpace X := X.metric
      ∃ F : Finset X,
      let G := SphereNet.graph δ (Subtype.val : F → X)
      IsNet δ (Subtype.val : F → X) ∧
      (Fintype.card F : ℝ≥0∞) ≤ ENNReal.ofReal P * areaMeasure (actualWeight C) univ ∧
      (Nonempty (X ≃ₜ WP.Topology.StandardOrientable.model 0 0) → ∀ u : ℝ, 1 ≤ u →
        ((resistanceFailureVertices G c u).card : ℝ≥0∞) ≤
          ENNReal.ofReal (c⁻¹ * resistanceFailureRate u) * (Fintype.card F : ℝ≥0∞)) ∧
      ∃ assign : Fin n → F,
        (∀ i, dist (α := X) (newPoint C.lift.group (sourceCuspEquiv C (C.labels i)))
          (assign i).val < δ) ∧
        (∀ v, ((Finset.univ : Finset (Fin n)).filter (fun j => assign j = v)).card ≤ dc) ∧
        ∀ (j : Fin n) (u : ℝ), u₀ ≤ u → ∀ B : Finset F,
          (B.card : ℝ) ≤ c⁻¹ * u →
          ENNReal.ofReal (c * Real.log u) ≤ effectiveResistance G (assign j) B →
          ∃ φ : OrbitSurface C.lift.group → ℝ, Continuous φ ∧
            (∀ q, φ q ∈ Icc (0 : ℝ) 1) ∧
            (∀ q, infDist q (closure (cuspRegion C.lift.group normInnerCut
              (C.atlas.generator (C.labels j)))) ≤ R → φ q = 1) ∧
            MemLp (fun q => (φ q : ℂ)) 2 (OrbitSurface.area C.lift.group) ∧
            weakEnergy C.lift.group (fun q => (φ q : ℂ)) ≤ ENNReal.ofReal (E / Real.log u) ∧
            OrbitSurface.area C.lift.group {q | φ q ≠ 0} ≤ ENNReal.ofReal (Q * u)

set_option maxHeartbeats 3600000 in
-- Use the common intrinsic metric for graph distances and the old-support estimate.
open _root_.Classical in
private theorem presmoothing_from_net_bounds (R : ℝ) (hR : 0 ≤ R) {δ c : ℝ}
    (hδ : 0 < δ) (hc : 0 < c) (hdata : NetBounds δ c) : MarkedPresmoothing R δ c := by
  obtain ⟨r, hr, hpack⟩ := actual_n1_closed_cusp_packing
  obtain ⟨R₀, hR₀, hdist⟩ := actual_filled_old_neighborhood_radius R hR
  let p := ⌈(2 * δ + 2 * r + 1 + 2 * δ) / δ⌉₊
  have hp : 0 < p := Nat.ceil_pos.mpr (by positivity)
  have hreach : 2 * δ + 2 * r + 1 + 2 * δ ≤ p * δ :=
    (div_le_iff₀ hδ).mp (Nat.le_ceil _)
  let b := (2401 : ℝ) ^ (p + 2) * (6 * δ ^ 2)
  let dc := ⌈b / capLowerMass⌉₊
  let m := ⌈(R₀ + 3 * δ) / δ⌉₊
  have hm : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hm' : R₀ + 3 * δ ≤ m * δ := (div_le_iff₀ hδ).mp (Nat.le_ceil _)
  let z := 4 * ((m + 2 : ℕ) : ℝ) / c + 1
  let P := 1 / (δ / 4) ^ 2
  let M := 6 * (2 * δ) ^ 2
  let E := 2 * M * (4802 / δ) ^ 2 * (2 * (4 / c))
  let Q := (M + dc * capCircumference) / c
  have hz : 0 < z := by unfold z; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have hM : 0 < M := by unfold M; positivity
  have hP : 0 < P := by unfold P; positivity
  have hE : 0 < E := by unfold E; positivity
  have hQ : 0 ≤ Q := by unfold Q; positivity [capCircumference_pos]
  refine ⟨P, Real.exp z, E, Q, dc, hP, Real.one_lt_exp_iff.mpr hz, hE, hQ, ?_⟩
  intro Γ n C
  let _ := C.discrete
  let _ := C.free
  let _ : MeasurableSpace (FilledPoint C.lift.group) := borel _
  let _ : BorelSpace (FilledPoint C.lift.group) := ⟨rfl⟩
  intro root
  let X := sourcePointed C root
  let _ : MetricSpace X := X.metric
  let _ : MeasurableSpace X := borel _
  let _ : BorelSpace X := ⟨rfl⟩
  let g := sourceGeometry C root
  obtain ⟨hcomp, hseg, hvol, hcount⟩ := hdata Γ n C root
  obtain ⟨F, hs⟩ := exists_net X hδ
  let s : F → X := Subtype.val
  let G := SphereNet.graph δ s
  let U (i : F) := ball (s i) (2 * δ)
  have hlow (x) := (hvol x (δ / 4) (by positivity) (by linarith)).1
  have hd := degree_bound hδ hs hlow (fun x => (hvol x _ (by positivity) le_rfl).2)
  have hcard : (Fintype.card F : ℝ≥0∞) ≤ ENNReal.ofReal P * areaMeasure (actualWeight C) univ := by
    have hl := net_card_bound hs hlow
    have hh : (Fintype.card F : ℝ) ≤ P * X.measure.real univ := by
      rw [show P * X.measure.real univ = X.measure.real univ / (δ / 4) ^ 2 by
        unfold P; ring]
      exact (le_div_iff₀ (by positivity)).mpr hl
    have he := ENNReal.ofReal_le_ofReal hh
    rw [ENNReal.ofReal_natCast, ENNReal.ofReal_mul hP.le,
      ofReal_measureReal (measure_ne_top _ _), g.area_eq] at he
    exact he
  have hball (x : X) :
      areaMeasure (actualWeight C) (ball x (2 * δ + 2 * r + 1)) ≤ ENNReal.ofReal b := by
    have hh := ball_growth hδ hs hd (fun y => (hvol y δ hδ (by linarith)).2)
      hseg _ hp hreach x
    have he := ENNReal.ofReal_le_ofReal hh
    rw [ofReal_measureReal (measure_ne_top _ _), g.area_eq] at he
    exact he
  have hsmall (i : F) : areaMeasure (actualWeight C) (U i) ≤ ENNReal.ofReal M := by
    have he := ENNReal.ofReal_le_ofReal (hvol (s i) (2 * δ) (by positivity) (by linarith)).2
    rw [ofReal_measureReal (measure_ne_top _ _), g.area_eq] at he
    exact he
  let center := fun j => newPoint C.lift.group (sourceCuspEquiv C j)
  choose assign ha using fun j => hs.2 (center j)
  obtain ⟨hmult, hcup⟩ := hpack Γ n C root assign s s U (2 * δ) b hb hball
    (fun j => (ha j).le.trans (by linarith)) (fun _ _ hx => (mem_ball.mp hx).le)
  refine ⟨F, hs, hcard, fun hS => hcount hS F s hs, fun i => assign (C.labels i),
    fun i => ha (C.labels i), ?_, ?_⟩
  · intro v
    apply le_trans _ (hmult v)
    apply Finset.card_le_card_of_injOn C.labels
    · intro i hi
      simpa only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] using hi
    · exact C.labels.injective.injOn
  intro j u hu B hB hres
  let S := {q : OrbitSurface C.lift.group | infDist q (closure
    (cuspRegion C.lift.group normInnerCut (C.atlas.generator (C.labels j)))) ≤ R}
  have hplateau (q : OrbitSurface C.lift.group) (hq : q ∈ S) (i : F)
      (hi : dist (α := X) (oldPoint C.lift.group q) (s i) < 2 * δ) :
      G.edist (assign (C.labels j)) i ≤ (m + 2 : ℕ) := by
    let y : X := oldPoint C.lift.group q
    let a : X := center (C.labels j)
    have hh := hdist Γ n C (C.labels j) y (Or.inl ⟨q, hq, rfl⟩)
    rw [← g.metric_eq] at hh
    have h₁ : dist a y < R₀ := (ENNReal.ofReal_lt_ofReal_iff hR₀).mp hh
    have h₂ : dist a (s (assign (C.labels j))) < δ := ha _
    have h₃ : dist y (s i) < 2 * δ := hi
    apply graph_distance hδ hs hseg hm
    exact (dist_triangle_left _ _ a).trans (by linarith [dist_triangle a y (s i)])
  have hlog := Real.log_le_log (Real.exp_pos z) hu
  rw [Real.log_exp] at hlog
  have hbudget : 4 * ((m + 2 : ℕ) : ℝ) ≤ c * Real.log u := by
    have h : 4 * ((m + 2 : ℕ) : ℝ) / c ≤ Real.log u := by unfold z at hlog; linarith
    exact ((div_le_iff₀ hc).mp h).trans_eq (mul_comm _ _)
  exact good_net_cutoff C root s δ M c hδ hM.le hc (m + 2) dc (assign (C.labels j))
    S hs hd hsmall hcup hplateau u (hz.trans_le hlog) hbudget B hB hres

set_option maxHeartbeats 2000000 in
-- The intrinsic weight, the local charts and the pointed metric coincide by construction.
private theorem actual_net_bounds : ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ NetBounds δ c := by
  obtain ⟨K, hK, hcurv⟩ := actual_original_curvature_uniform
  obtain ⟨ε, hε, hi⟩ := actual_uniform_global_injectivity
  obtain ⟨δ, hδ, hδ₁, hsize⟩ := small_radius K ε hε
  obtain ⟨c, hc, hcount⟩ := sphere_net_resistance_count K δ hK.le hδ hsize
  refine ⟨δ, c, hδ, hc, ?_⟩
  intro Γ n C root X _metric
  let _ := C.discrete
  let _ := C.free
  let g := sourceGeometry C root
  have hconn : IsConnected (univ : Set X) := by
    change IsConnected (univ : Set (FilledPoint C.lift.group))
    exact isConnected_univ
  have hcomp : CompactSpace X := normal_source_filling_compact C
  have hinj := hi Γ n C
  have hseg : ∀ x y : X, ∃ γ : ℝ → X, IsN1MinimizingSegment x y γ := fun x y =>
    (actual_normal_minimizing_segment_comparison X g hconn ε hε hinj.le x y).imp
      (fun _ h => h.1)
  have h₁ : letI := g.charts
      ∀ i z, z ∈ (g.atlas.chart i).target → |localCurvature g.weight i z| ≤ K :=
    fun i z hz => hcurv Γ n C (chartBase C i) z hz
  have h₂ : letI := g.charts; ENNReal.ofReal (5 * δ) < globalInjectivityRadius g.weight :=
    (ENNReal.ofReal_le_ofReal hδ₁.le).trans_lt hinj
  exact ⟨hcomp, hseg, ball_bounds X g hK.le hsize h₁ h₂,
    fun hS => hcount X g hcomp hS h₁ h₂ hseg⟩

/-- Pre-smoothing on the actual filled sphere without a triangulation
hypothesis. The graph and its resistance estimate are constructed inside. -/
theorem filled_net_presmoothing (R : ℝ) (hR : 0 ≤ R) : NetPresmoothing R := by
  obtain ⟨δ, c, hδ, hc, hdata⟩ := actual_net_bounds
  obtain ⟨P, u₀, E, Q, dc, hP, hu₀, hE, hQ, hgood⟩ :=
    presmoothing_from_net_bounds R hR hδ hc hdata
  refine ⟨δ, P, c, u₀, E, Q, dc, hP, hc, hu₀, hE, hQ, ?_⟩
  intro Γ n C
  let _ := C.discrete
  let _ := C.free
  let _ : MeasurableSpace (FilledPoint C.lift.group) := borel _
  intro root
  obtain ⟨F, _, hcard, hcount, a, _, hmult, hcut⟩ := hgood Γ n C root
  exact ⟨F, hcard, hcount, a, hmult, hcut⟩

end WP.V5.Spectral.PlanarCutoffs

end

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open WP WP.External WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.GenuineChildCut WP.External.HyperbolicPacking
open WP.V5.Spectral.ModifiedArea WP.V5.Spectral.ActualFilledNormal WP.V5.MeasuredGeometry
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Spectral.SourceCuspFilling
open Set MeasureTheory
open scoped ENNReal
local notation "G₀" => Cutting.commonGeometry Sparse.Cubic.geometric_higher
local notation "I₀" => (G₀).toIntersectionRealization
local notation "h₀" => actual_joint_cohomological_comparison
local notation "T₀" => actualCanonicalWPMulticurveTopology I₀ h₀
local notation "W₀" => actualCanonicalPositiveWPSource I₀ h₀
local notation "J₀" => (exists_actual_canonical_positive_WP_bordered_slices I₀ h₀).choose
local notation "μ₀" => actual_canonical_WP_mirzakhaniIntegration I₀ h₀

namespace WP.V5.Spectral.PlanarCutoffs

set_option maxHeartbeats 3200000 in
-- The physical moduli, its filled metric and its measure are the same on both sides.
open _root_.Classical in
/-- The two inequalities in the assigned-root estimate for intrinsic finite nets.
The choice of net and nearby center precedes the resistance scale. -/
theorem joint_cusp_net_count :
    ∃ (δ P c B : ℝ) (K : ℕ), 0 < δ ∧ 0 < P ∧ 0 < c ∧ 0 < B ∧
    ∀ (n : ℕ), 3 ≤ n → ∀ (hs : WP.Stable 0 n) (p : ∀ X, FilledWPSphere (W₀) hs X),
      let Ω := (G₀).Moduli 0 n (fun _ => 0)
      let S := fun X : Ω => jointFilledSphere hs X (p X)
      ∃ F : ∀ X, Finset (S X),
        (∀ X, SphereNet.IsNet δ (Subtype.val : F X → S X)) ∧
        ∃ assign : ∀ X, Fin n → F X,
          (∀ X i, let C := ((W₀).typeData 0 n hs).sourceCusps X
            dist (α := S X) (newPoint C.lift.group (sourceCuspEquiv C (C.labels i)))
              (assign X i).val < δ) ∧
          (∀ X v, (Finset.univ.filter (fun i => assign X i = v)).card ≤ K) ∧
          ∀ u : ℝ, 1 ≤ u →
          let bad := fun X => resistanceFailureVertices
            (SphereNet.graph δ (Subtype.val : F X → S X)) c u
          let rate := ENNReal.ofReal (c⁻¹ * resistanceFailureRate u)
          let cost := (n : ℝ≥0∞)⁻¹ * (((K : ℝ≥0∞) * rate) *
            ∫⁻ X, (Fintype.card (F X) : ℝ≥0∞) ∂wpProbability (G₀) 0 n)
          meanBadLabelFraction (wpProbability (G₀) 0 n) n
            (fun X i => assign X i ∈ bad X) ≤ cost ∧
          cost ≤ ENNReal.ofReal (P * B * (K * c⁻¹) * resistanceFailureRate u) := by
  obtain ⟨δ, c, hδ, hc, hdata⟩ := actual_net_bounds
  obtain ⟨P, _, _, _, K, hP, _, _, _, hgood⟩ :=
    presmoothing_from_net_bounds 0 le_rfl hδ hc hdata
  obtain ⟨B, hB, harea⟩ := wpModifiedArea_sphere_lintegral_bound W₀ T₀ μ₀ J₀
  refine ⟨δ, P, c, B, K, hδ, hP, hc, hB, ?_⟩
  intro n hn hs p Ω S
  let C (X : Ω) := ((W₀).typeData 0 n hs).sourceCusps X
  let _ (X : Ω) := (C X).discrete
  let _ (X : Ω) := (C X).free
  let F (X : Ω) : Finset (S X) := (hgood _ _ (C X) (p X)).choose
  have hd (X : Ω) := (hgood _ _ (C X) (p X)).choose_spec
  let a (X : Ω) : Fin n → F X := (hd X).2.2.2.choose
  have ha (X : Ω) := (hd X).2.2.2.choose_spec
  refine ⟨F, fun X => (hd X).1, a, fun X => (ha X).1, fun X => (ha X).2.1, ?_⟩
  intro u hu bad rate cost
  let μ := wpProbability (G₀) 0 n
  constructor
  · refine mean_bad_labels_le_expected_vertex_count μ n K rate ENNReal.ofReal_ne_top
      (fun X => ↥(F X)) bad a _ ?_ ?_ (fun _ _ h => h)
    · intro X
      have hS : Nonempty (S X ≃ₜ WP.Topology.StandardOrientable.model 0 0) :=
        wp_filled_sphere WP.Topology.PlanarCaps.actual_closed_planar_boundary_capping W₀ n hs X
      exact (hd X).2.2.1 hS u hu
    · intro X v
      apply le_trans _ ((ha X).2.1 v)
      apply Finset.card_le_card
      intro i hi
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hi
  have hv : (∫⁻ X, (Fintype.card (F X) : ℝ≥0∞) ∂μ) ≤
      ENNReal.ofReal P * ENNReal.ofReal (B * n) := by
    calc
      _ ≤ ∫⁻ X, ENNReal.ofReal P * (S X).measure univ ∂μ :=
        lintegral_mono fun X => (hd X).2.1
      _ = ENNReal.ofReal P * ∫⁻ X, (S X).measure univ ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := mul_le_mul' le_rfl (harea n hn hs)
  unfold cost rate
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl hv)).trans_eq ?_
  have hnorm : (n : ℝ≥0∞)⁻¹ * n = 1 :=
    ENNReal.inv_mul_cancel (by exact_mod_cast (show n ≠ 0 by omega)) (ENNReal.natCast_ne_top n)
  rw [show P * B * (K * c⁻¹) * resistanceFailureRate u =
      P * B * (K * (c⁻¹ * resistanceFailureRate u)) by ring,
    ENNReal.ofReal_mul hB.le, ENNReal.ofReal_natCast,
    ENNReal.ofReal_mul (show 0 ≤ P * B by positivity),
    ENNReal.ofReal_mul hP.le, ENNReal.ofReal_mul (Nat.cast_nonneg K), ENNReal.ofReal_natCast]
  calc
    _ = ((n : ℝ≥0∞)⁻¹ * n) * (ENNReal.ofReal P * ENNReal.ofReal B *
        ((K : ℝ≥0∞) * ENNReal.ofReal (c⁻¹ * resistanceFailureRate u))) := by ac_rfl
    _ = _ := by rw [hnorm, one_mul]

end WP.V5.Spectral.PlanarCutoffs

end

/-! Uniform intrinsic cutoff from separated nets and a compact radial kernel. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open WP WP.External WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.GenuineChildCut WP.External.HyperbolicPacking
open WP.V5.Spectral.ModifiedArea WP.V5.Spectral.ActualFilledNormal WP.V5.MeasuredGeometry
open Set MeasureTheory
open scoped ENNReal UpperHalfPlane MatrixGroups
local notation "G₀" => Cutting.commonGeometry Sparse.Cubic.geometric_higher
local notation "I₀" => (G₀).toIntersectionRealization
local notation "h₀" => actual_joint_cohomological_comparison
local notation "W₀" => actualCanonicalPositiveWPSource I₀ h₀
local notation "J₀" => (exists_actual_canonical_positive_WP_bordered_slices I₀ h₀).choose

local notation "T₀" => actualCanonicalWPMulticurveTopology I₀ h₀
local notation "μ₀" => actual_canonical_WP_mirzakhaniIntegration I₀ h₀
namespace WP.V5.CuspOpening

open WP.V5.Spectral.PlanarCutoffs
open WP.V5.Spectral.CuspAngularNorm
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps

open WP.V5.Geometry.ConformalNormal
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Spectral.SourceCuspFilling
open Metric WP.Geometry.HyperbolicModel.CutoffSmoothing

set_option maxHeartbeats 5200000 in
-- The intrinsic angular event and measured sphere source are reduced simultaneously.
open _root_.Classical in
/-- The intrinsic original fixed cusp estimate, with the area and incidence
bounds obtained directly from separated nets on the actual filled sphere. -/
theorem joint_net_failure_probability_radial :
    ∃ (M : NNReal) (u₀ E Q C₀ : ℝ), 1 < u₀ ∧ 0 < E ∧ 0 ≤ Q ∧ 0 < C₀ ∧
      ∀ (N : ℕ), 1 ≤ N → ∀ (hs : WP.Stable 0 (N + 2)) (j : Fin (N + 2)) (u : ℝ), u₀ ≤ u →
    let μ := wpProbability (G₀) 0 (N + 2)
    let bad := {X : (G₀).Moduli 0 (N + 2) (fun _ => 0) |
      let C := ((W₀).typeData 0 (N + 2) hs).sourceCusps X
      let _ := C.discrete
      let _ := C.free
      ¬HasOriginalCuspCutoff C.lift.group (C.atlas.generator (C.labels j)) M
        (ENNReal.ofReal (Q * u)) (ENNReal.ofReal (E / Real.log u))}
    NullMeasurableSet bad μ ∧
    ∃ B : Set ((G₀).Moduli 0 (N + 2) (fun _ => 0)), MeasurableSet B ∧ bad ⊆ B ∧
      μ bad = μ B ∧ μ B ≤ ENNReal.ofReal (C₀ * resistanceFailureRate u) := by
  let α : ℝ := 1 / 8
  have hα₀ : 0 < α := by norm_num [α]
  have hα : α < 1 / 2 := by norm_num [α]
  let R : ℝ := 3
  have hR : 0 < R := by norm_num [R]
  obtain ⟨δ, P, c, u₀, E, Q, dc, hP, hc, hu₀, hE, _, hgood⟩ :=
    filled_net_presmoothing R hR.le
  obtain ⟨C₀, hC, hmean⟩ := original_wp_bad_cusp_mean_bound W₀ T₀ μ₀ J₀ dc P c hP hc
  let J := max E Q
  have hJE : E ≤ J := le_max_left _ _
  have hJQ : Q ≤ J := le_max_right _ _
  obtain ⟨M, C₁, hC₁, hsmooth⟩ := quantitative_radial_cutoff α hα₀ hα J (hE.trans_le hJE)
  refine ⟨M, u₀, C₁, C₁, C₀, hu₀, hC₁, hC₁.le, hC, ?_⟩
  intro N hN hs j u hu μ bad
  let a := ENNReal.ofReal (C₁ * u)
  let b := ENNReal.ofReal (C₁ / Real.log u)
  obtain ⟨hm, he, B, hB, hsub, hmass⟩ := joint_cusp_failure_eq_uniform N hs j M a b
  refine ⟨hm, B, hB, hsub, hmass.symm, (hmass.trans he).le.trans ?_⟩
  let Ω := (G₀).Moduli 0 (N + 2) (fun _ => 0)
  let C (X : Ω) := ((W₀).typeData 0 (N + 2) hs).sourceCusps X
  let _ (X : Ω) := (C X).discrete
  let _ (X : Ω) := (C X).free
  let root (X : Ω) : FilledPoint (C X).lift.group :=
    oldPoint (C X).lift.group (OrbitSurface.projection (C X).lift.group UpperHalfPlane.I)
  let S (X : Ω) := sourcePointed (C X) (root X)
  let _ (X : Ω) : MetricSpace (S X) := (S X).metric
  let mesh (X : Ω) : Finset (S X) :=
    (hgood _ _ (C X) (root X)).choose
  have hspec (X : Ω) := (hgood _ _ (C X) (root X)).choose_spec
  let V (X : Ω) := ↥(mesh X)
  let _ (X : Ω) : Fintype (V X) := inferInstanceAs (Fintype ↥(mesh X))
  let graph (X : Ω) := SphereNet.graph δ (Subtype.val : mesh X → S X)
  let assign (X : Ω) : Fin (N + 2) → V X := (hspec X).2.2.choose
  let fail (X : Ω) (i : Fin (N + 2)) := ¬HasOriginalCuspCutoff (C X).lift.group
    ((C X).atlas.generator ((C X).labels i)) M a b
  refine hmean (N + 2) (by omega) hs u (hu₀.le.trans hu) V graph assign fail
    (fun X => (hspec X).1) ?_ ?_ ?_
  · intro X
    have hS : Nonempty (S X ≃ₜ WP.Topology.StandardOrientable.model 0 0) :=
      wp_filled_sphere WP.Topology.PlanarCaps.actual_closed_planar_boundary_capping
        W₀ (N + 2) hs X
    exact (hspec X).2.1 hS u (hu₀.le.trans hu)
  · intro X v
    apply le_trans _ ((hspec X).2.2.choose_spec.1 v)
    apply Finset.card_le_card
    intro i hi
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hi
  intro X i hbad
  by_contra hnot
  have hex : ∃ B : Finset (V X), (B.card : ℝ) ≤ c⁻¹ * u ∧
      ENNReal.ofReal (c * Real.log u) ≤ effectiveResistance (graph X) (assign X i) B := by
    by_contra h
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  obtain ⟨B', hcard, hres⟩ := hex
  obtain ⟨f, hf, hrange, hplateau, _, henergy, harea⟩ :=
    (hspec X).2.2.choose_spec.2 i u hu B' hcard hres
  let U := closure (cuspRegion (C X).lift.group normInnerCut
    ((C X).atlas.generator ((C X).labels i)))
  have hball (q : OrbitSurface (C X).lift.group) (hq : q ∈ U)
      (y : OrbitSurface (C X).lift.group) (hy : y ∈ ball q R) : f y = 1 :=
    hplateau y ((infDist_le_dist_of_mem hq).trans (mem_ball.mp hy).le)
  have h1 : 1 < u := hu₀.trans_le hu
  have h2 := henergy.trans (ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right hJE (Real.log_pos h1).le))
  have h3 := harea.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hJQ (zero_le_one.trans h1.le)))
  obtain ⟨hlip, hφ, hone, hen, haf⟩ :=
    hsmooth (C X).lift.group U f u h1 hf.measurable hrange hball h2 h3
  exact hbad ⟨_, hlip, hφ, hone, haf, hen⟩

open private cutoff_scale_for_error from
  Papers.WP.Proof.RandomGeometry.V5CuspOpening.OriginalN1Cutoff

set_option maxHeartbeats 3500000 in
-- The physical model retains the original measured WP presentation on all labels.
open _root_.Classical in
/-- Both uniform conclusions of Appendix N.1, without a heat kernel, a permutation
hypothesis or a choice of exceptional sets depending on a sampled root. -/
theorem joint_net_original_radial_cutoff :
    ∃ (M : NNReal) (u₀ C₀ : ℝ), 1 < u₀ ∧ 0 < C₀ ∧
      (∀ (N : ℕ), 1 ≤ N → ∀ (hs : WP.Stable 0 (N+2)) (j : Fin (N+2)) (u : ℝ), u₀ ≤ u →
      ∃ B : Set ((G₀).Moduli 0 (N+2) (fun _ => 0)), MeasurableSet B ∧
        wpProbability (G₀) 0 (N+2) B ≤ ENNReal.ofReal (C₀*resistanceFailureRate u) ∧
        ∀ X ∉ B,
          let C := ((W₀).typeData 0 (N+2) hs).sourceCusps X
          letI := C.discrete
          letI := C.free
          HasOriginalCuspH1Cutoff C.lift.group (C.atlas.generator (C.labels j)) M
            (ENNReal.ofReal (C₀*u)) (ENNReal.ofReal (C₀ / Real.log u))) ∧
      ∀ ε p : ℝ, 0 < ε → 0 < p → ∃ a : ℝ, 0 < a ∧
      ∀ (N : ℕ), 1 ≤ N → ∀ (hs : WP.Stable 0 (N+2)) (j : Fin (N+2)),
      ∃ B : Set ((G₀).Moduli 0 (N+2) (fun _ => 0)), MeasurableSet B ∧
        wpProbability (G₀) 0 (N+2) B ≤ ENNReal.ofReal p ∧
        ∀ X ∉ B,
          let C := ((W₀).typeData 0 (N+2) hs).sourceCusps X
          letI := C.discrete
          letI := C.free
          HasOriginalCuspH1Cutoff C.lift.group (C.atlas.generator (C.labels j)) M
            (ENNReal.ofReal a) (ENNReal.ofReal ε) := by
  obtain ⟨M, u₀, E, Q, D, hu₀, hE, _, _, hprob⟩ :=
    joint_net_failure_probability_radial
  let C₀ := max E (max Q D)
  have hE₀ : E ≤ C₀ := le_max_left _ _
  have hQ₀ : Q ≤ C₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hD₀ : D ≤ C₀ := (le_max_right _ _).trans (le_max_right _ _)
  have hC : 0 < C₀ := hE.trans_le hE₀
  have hRate : ∀ (N : ℕ), 1 ≤ N → ∀ (hs : WP.Stable 0 (N+2)) (j : Fin (N+2)) (u : ℝ), u₀ ≤ u →
      ∃ B : Set ((G₀).Moduli 0 (N+2) (fun _ => 0)), MeasurableSet B ∧
        wpProbability (G₀) 0 (N+2) B ≤ ENNReal.ofReal (C₀*resistanceFailureRate u) ∧
        ∀ X ∉ B,
          let C := ((W₀).typeData 0 (N+2) hs).sourceCusps X
          letI := C.discrete
          letI := C.free
          HasOriginalCuspH1Cutoff C.lift.group (C.atlas.generator (C.labels j)) M
            (ENNReal.ofReal (C₀*u)) (ENNReal.ofReal (C₀ / Real.log u)) := by
    intro N hN hs j u hu
    obtain ⟨_, B, hb, hsB, _, hmass⟩ := hprob N hN hs j u hu
    have hv := hu₀.trans_le hu
    have hlog := Real.log_nonneg hv.le
    have hr : 0 ≤ resistanceFailureRate u :=
      mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hv.le) _) hlog
    refine ⟨B, hb, hmass.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hD₀ hr)), ?_⟩
    intro X hX
    let C := ((W₀).typeData 0 (N+2) hs).sourceCusps X
    let := C.discrete
    let := C.free
    let : IsFiniteMeasure (OrbitSurface.area C.lift.group) := ⟨lt_top_iff_ne_top.mpr
      ((source_lift_total_area W₀ hs X).trans_ne ENNReal.ofReal_ne_top)⟩
    have hCut : HasOriginalCuspCutoff C.lift.group (C.atlas.generator (C.labels j)) M
        (ENNReal.ofReal (Q * u)) (ENNReal.ofReal (E / Real.log u)) :=
      of_not_not fun h => hX (hsB h)
    obtain ⟨φ, hlip, hφ, hone, ha, he⟩ := hCut
    apply original_cusp_cutoff_weak_h1 _ _ _ _ _ ENNReal.ofReal_ne_top
    exact ⟨φ, hlip, hφ, hone,
      ha.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hQ₀ (zero_le_one.trans hv.le))),
      he.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hE₀ hlog))⟩
  refine ⟨M, u₀, C₀, hu₀, hC, hRate, ?_⟩
  intro ε p hε hp
  obtain ⟨u, hu, huE, huP⟩ := cutoff_scale_for_error (C := C₀) hu₀ hε hp
  refine ⟨C₀ * u, mul_pos hC (zero_lt_one.trans (hu₀.trans_le hu)), ?_⟩
  intro N hN hs j
  obtain ⟨B, hB, hPr, hgood⟩ := hRate N hN hs j u hu
  refine ⟨B, hB, hPr.trans (ENNReal.ofReal_le_ofReal huP), ?_⟩
  intro X hX
  obtain ⟨φ, hL, hφ, ho, ha, hl, gx, gy, hg, he⟩ := hgood X hX
  exact ⟨φ, hL, hφ, ho, ha, hl, gx, gy, hg, he.trans (ENNReal.ofReal_le_ofReal huE)⟩

end WP.V5.CuspOpening
