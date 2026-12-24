import Papers.WP.Proof.Probability.V5SpineMetricProposal.Target
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Basic

/-! The literal infimum of maximum clock and matching errors is a metric
on the existing càdlàg paths. Its open balls generate the given topology. -/
noncomputable section
open Set Filter
open scoped Topology ENNReal
namespace WP.Probability.SpineClassical
open SpineClassicalProposal

private def timeChangeError (x y : Path) (τ : TimeChange) : ℝ≥0∞ :=
  max (clockError τ) (matchingError x y τ)

private theorem j1_eq_inf (x y : Path) : j1EDist x y = ⨅ τ, timeChangeError x y τ := rfl

private theorem clockError_inv (τ : TimeChange) : clockError τ.symm = clockError τ := by
  unfold clockError
  rw [← τ.toEquiv.iSup_comp (g := fun t : Time => edist (τ.symm t).val t.val)]
  simp only [OrderIso.coe_toEquiv, OrderIso.symm_apply_apply, edist_comm]

private theorem matchingError_inv (x y : Path) (τ : TimeChange) :
    matchingError y x τ.symm = matchingError x y τ := by
  unfold matchingError
  rw [← τ.toEquiv.iSup_comp (g := fun t : Time => edist (y.val (τ.symm t)) (x.val t))]
  simp only [OrderIso.coe_toEquiv, OrderIso.symm_apply_apply, edist_comm]

private theorem j1_self (x : Path) : j1EDist x x = 0 := by
  refine le_antisymm ((iInf_le (timeChangeError x x) (OrderIso.refl Time)).trans ?_) bot_le
  simp [timeChangeError, clockError, matchingError]

private theorem j1_symm_le (x y : Path) : j1EDist x y ≤ j1EDist y x := by
  refine le_iInf fun τ => ?_
  calc
    j1EDist x y ≤ timeChangeError x y τ.symm := iInf_le _ _
    _ = timeChangeError y x τ := by rw [timeChangeError, clockError_inv, matchingError_inv, timeChangeError]

private theorem j1_symm (x y : Path) : j1EDist x y = j1EDist y x :=
  le_antisymm (j1_symm_le x y) (j1_symm_le y x)

private theorem timeChangeError_comp (x y z : Path) (τ σ : TimeChange) :
    timeChangeError x z (σ.trans τ) ≤ timeChangeError x y τ + timeChangeError y z σ := by
  unfold timeChangeError
  apply max_le
  · apply iSup_le
    intro t
    calc
      edist (τ (σ t)).val t.val ≤ edist (τ (σ t)).val (σ t).val + edist (σ t).val t.val :=
        edist_triangle _ _ _
      _ ≤ _ := add_le_add ((le_iSup (fun u : Time => edist (τ u).val u.val) (σ t)).trans
        (le_max_left _ _)) ((le_iSup (fun u : Time => edist (σ u).val u.val) t).trans
        (le_max_left _ _))
  · apply iSup_le
    intro t
    calc
      edist (x.val (τ (σ t))) (z.val t) ≤
          edist (x.val (τ (σ t))) (y.val (σ t)) + edist (y.val (σ t)) (z.val t) :=
        edist_triangle _ _ _
      _ ≤ _ := add_le_add ((le_iSup (fun u : Time => edist (x.val (τ u)) (y.val u)) (σ t)).trans
        (le_max_right _ _)) ((le_iSup (fun u : Time => edist (y.val (σ u)) (z.val u)) t).trans
        (le_max_right _ _))

private theorem j1_triangle (x y z : Path) : j1EDist x z ≤ j1EDist x y + j1EDist y z := by
  rw [j1_eq_inf x y, j1_eq_inf y z, ENNReal.iInf_add]
  refine le_iInf fun τ => ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun σ => (iInf_le (timeChangeError x z) (σ.trans τ)).trans ?_
  exact timeChangeError_comp x y z τ σ

private theorem j1_ne_top (x y : Path) : j1EDist x y ≠ ⊤ := by
  have hbound (p : Path) : Bornology.IsBounded (range p.val) := by
    rw [← image_univ]
    exact isBounded_image_of_isCadlag_of_isCompact p.cadlag isCompact_univ
  obtain ⟨Cx, hx⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp (hbound x)
  obtain ⟨Cy, hy⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp (hbound y)
  have h (t : Time) : dist (x.val t) (y.val t) ≤ Cx + Cy := by
    have hy' := hy (mem_range_self t)
    rw [Metric.mem_closedBall, dist_comm] at hy'
    exact (dist_triangle _ (0 : ℝ) _).trans (add_le_add (hx (mem_range_self t)) hy')
  have hmatch : matchingError x y (OrderIso.refl Time) ≤ ENNReal.ofReal (Cx + Cy) := by
    apply iSup_le
    intro t
    rw [OrderIso.refl_apply, edist_dist]
    exact ENNReal.ofReal_le_ofReal (h t)
  apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
  refine (iInf_le (timeChangeError x y) (OrderIso.refl Time)).trans ?_
  simpa [timeChangeError, clockError] using hmatch

private theorem timeChangeError_lt_exists (x y : Path) (h : j1EDist x y = 0) (ε : ℝ)
    (hε : 0 < ε) : ∃ τ, timeChangeError x y τ < ENNReal.ofReal ε :=
  iInf_lt_iff.mp (h ▸ ENNReal.ofReal_pos.mpr hε : j1EDist x y < ENNReal.ofReal ε)

private theorem j1_separates {x y : Path} (h : j1EDist x y = 0) : x = y := by
  cases x with
  | mk xv hx =>
    cases y with
    | mk yv hy =>
      congr 1
      funext t
      by_contra hne
      let D := dist (xv t) (yv t)
      have hD : 0 < D := dist_pos.mpr hne
      obtain ⟨δx, hδx, hleft⟩ := (Metric.continuousWithinAt_iff.mp (hx.1 t)) (D/3) (by positivity)
      obtain ⟨δy, hδy, hright⟩ := (Metric.continuousWithinAt_iff.mp (hy.1 t)) (D/3) (by positivity)
      let ε := min (min (δx/2) δy) (D/3)
      have hε : 0 < ε := lt_min (lt_min (by positivity) hδy) (by positivity)
      obtain ⟨τ,hτ⟩ := timeChangeError_lt_exists ⟨xv,hx⟩ ⟨yv,hy⟩ h ε hε
      have hτclock (s : Time) : dist (τ s) s < ε := by
        have hh := ((le_iSup (fun u : Time => edist (τ u).val u.val) s).trans
          (le_max_left (clockError τ) (matchingError ⟨xv,hx⟩ ⟨yv,hy⟩ τ))).trans_lt hτ
        rw [edist_dist] at hh
        exact (ENNReal.ofReal_lt_ofReal_iff hε).mp hh
      have hτmatch (s : Time) : dist (xv (τ s)) (yv s) < ε := by
        have hh := ((le_iSup (fun u : Time => edist (xv (τ u)) (yv u)) s).trans
          (le_max_right (clockError τ) (matchingError ⟨xv,hx⟩ ⟨yv,hy⟩ τ))).trans_lt hτ
        rw [edist_dist] at hh
        exact (ENNReal.ofReal_lt_ofReal_iff hε).mp hh
      -- Both comparison times approach t from its right, including when t is an endpoint.
      let u := max t (τ.symm t)
      have hu : t ≤ u := le_max_left _ _
      have hτu : t ≤ τ u := by
        simpa only [OrderIso.apply_symm_apply] using τ.monotone (le_max_right t (τ.symm t))
      have hut : dist u t < ε := by
        rcases le_total t (τ.symm t) with htu | htu
        · have hh := hτclock (τ.symm t)
          rw [OrderIso.apply_symm_apply, dist_comm] at hh
          simpa only [u, max_eq_right htu] using hh
        · simpa only [u, max_eq_left htu, dist_self] using hε
      have hτut : dist (τ u) t < δx := by
        have hh := dist_triangle (τ u) u t
        have hεx : ε ≤ δx/2 := (min_le_left _ _).trans (min_le_left _ _)
        linarith [hτclock u]
      have hδyu : dist u t < δy := hut.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      have hxsmall : dist (xv (τ u)) (xv t) < D/3 := by
        rcases hτu.eq_or_lt with he | hl
        · rw [← he, dist_self]; positivity
        · exact hleft (show τ u ∈ Ioi t from hl) hτut
      have hysmall : dist (yv u) (yv t) < D/3 := by
        rcases hu.eq_or_lt with he | hl
        · rw [← he, dist_self]; positivity
        · exact hright (show u ∈ Ioi t from hl) hδyu
      have hsum := (dist_triangle (xv t) (xv (τ u)) (yv t)).trans
        (add_le_add_right (dist_triangle (xv (τ u)) (yv u) (yv t)) _)
      rw [dist_comm (xv t) (xv (τ u))] at hsum
      change D ≤ _ at hsum
      have hεD : ε ≤ D/3 := min_le_right _ _
      exact (lt_irrefl D) (by linarith [hτmatch u])

@[instance_reducible] private def literalJ1EMetric : EMetricSpace Path where
  toPseudoEMetricSpace := PseudoEMetricSpace.ofEDist j1EDist j1_self j1_symm j1_triangle
  eq_of_edist_eq_zero := j1_separates

private theorem literalJ1_topology :
    literalJ1EMetric.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace Path) := by
  let jTop : TopologicalSpace Path := inferInstance
  let e := literalJ1EMetric.toPseudoEMetricSpace
  change e.toUniformSpace.toTopologicalSpace = jTop
  apply le_antisymm
  · apply TopologicalSpace.le_generateFrom_iff_subset_isOpen.mpr
    rintro s ⟨x, r, _, rfl⟩
    exact @Metric.isOpen_eball Path x e r
  · apply TopologicalSpace.le_def.mpr
    intro s hs
    apply (@isOpen_iff_forall_mem_open Path jTop s).mpr
    intro x hx
    obtain ⟨r, hr, hsub⟩ := (@EMetric.isOpen_iff Path s e).mp hs x hx
    refine ⟨{y | j1EDist y x < r}, hsub, ?_, ?_⟩
    · exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨x, r, hr, rfl⟩
    · change j1EDist x x < r
      rwa [j1_self]

/-- The original J1 distance and topology, including time-one jumps. -/
theorem classical_j1_literal_metric : SpineMetricProposal.J1LiteralMetricTarget := by
  exact ⟨@EMetricSpace.toMetricSpace Path literalJ1EMetric j1_ne_top,
    rfl, literalJ1_topology⟩

/-- The literal J1 topology has the clock and uniform matching
characterization on the existing càdlàg paths. -/
theorem classical_j1_tendsto_iff (x : ℕ → Path) (y : Path) :
    Tendsto x atTop (𝓝 y) ↔
      ∃ τ : ℕ → TimeChange,
        Tendsto (fun n => clockError (τ n)) atTop (𝓝 0) ∧
        Tendsto (fun n => matchingError (x n) y (τ n)) atTop (𝓝 0) := by
  obtain ⟨m, hm, hmt⟩ := classical_j1_literal_metric
  let : MetricSpace Path := m.replaceTopology hmt.symm
  have hd (p q : Path) : edist p q = j1EDist p q := congrFun (congrFun hm p) q
  constructor
  · intro h
    let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
    have hε (n : ℕ) : 0 < ε n := by
      dsimp [ε]
      positivity
    have hw (n : ℕ) : ∃ τ, timeChangeError (x n) y τ <
        ENNReal.ofReal (dist (x n) y + ε n) := by
      apply iInf_lt_iff.mp
      rw [← j1_eq_inf, ← hd, edist_dist]
      exact (ENNReal.ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos dist_nonneg (hε n))).mpr
        (lt_add_of_pos_right _ (hε n))
    choose τ hτ using hw
    have hDist : Tendsto (fun n => dist (x n) y) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp h
    have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hBound : Tendsto (fun n => ENNReal.ofReal (dist (x n) y + ε n)) atTop (𝓝 0) := by
      simpa only [zero_add, ENNReal.ofReal_zero] using
        ENNReal.tendsto_ofReal (hDist.add hεlim)
    have hChange : Tendsto (fun n => timeChangeError (x n) y (τ n)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hBound
        (fun _ => zero_le) (fun n => (hτ n).le)
    exact ⟨τ,
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hChange
        (fun _ => zero_le) (fun _ => le_max_left _ _),
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hChange
        (fun _ => zero_le) (fun _ => le_max_right _ _)⟩
  · rintro ⟨τ, hClock, hMatch⟩
    apply EMetric.tendsto_nhds.2
    intro ε hε
    filter_upwards [hClock.eventually_lt_const hε, hMatch.eventually_lt_const hε] with n h₁ h₂
    rw [hd]
    exact (iInf_le (timeChangeError (x n) y) (τ n)).trans_lt (max_lt h₁ h₂)

end WP.Probability.SpineClassical
