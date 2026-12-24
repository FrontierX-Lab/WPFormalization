import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.FiniteContourCosts

/-! Uniform control of individual discrete edges in the *limiting* labelled tree
quotient. Compactness in both contour arguments allows an unbounded number of
successor edges and changes of representatives. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter Set
open scoped Topology unitInterval ENNReal

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.LimitComparison
open WP.V5.Brownian.TangentCoding

/-- Either a change of corner at a fixed tree vertex or a short labelled arc. -/
def Step (e z : C(ℝ, ℝ)) (a : ℝ) (s t : I) : Prop :=
  finiteTreeSame 1 e s t ∨ circleLabelCost 1 z s t ≤ a

/-- A chain in a specified set, with step size measured in a second metric. -/
def SmallChain {A X : Type*} [PseudoMetricSpace X] (p : A → X) (K : Set A)
    (r : ℝ) (s t : A) : Prop :=
  ∃ (N : ℕ) (g : ℕ → A), g 0 = s ∧ g N = t ∧
    (∀ i ≤ N, g i ∈ K) ∧ ∀ i < N, dist (p (g i)) (p (g (i + 1))) < r

variable {e z : C(ℝ, ℝ)} {E Z : ℕ → C(ℝ, ℝ)} {a : ℕ → ℝ}

private theorem step_zero {s t : I} (h : Step e z 0 s t) :
    dist (finiteCodeProjection 1 e z s) (finiteCodeProjection 1 e z t) = 0 := by
  rcases h with ht | hz
  · change (chainEDistance (finiteTreeSame 1 e) (finiteCost 1 z) s t).toReal = 0
    rw [chainEDistance_zero_of_tree_same _ _ ht, ENNReal.toReal_zero]
  apply le_antisymm _ dist_nonneg
  have hd := codeProjection_dist_le (finiteTreeSame 1 e) (finiteCost 1 z)
    (fun _ _ => ENNReal.ofReal_ne_top) s t
  exact hd.trans (by rw [finiteCost, ENNReal.ofReal_of_nonpos hz, ENNReal.toReal_zero])

private abbrev P := C(ℝ, ℝ) × C(ℝ, ℝ) × ℝ

theorem steps_small (hE : Tendsto E atTop (𝓝 e)) (hZ : Tendsto Z atTop (𝓝 z))
    (ha : Tendsto a atTop (𝓝 0)) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop, ∀ s t : I, Step (E n) (Z n) (a n) s t →
      dist (finiteCodeProjection 1 e z s) (finiteCodeProjection 1 e z t) < r := by
  let p := finiteCodeProjection 1 e z
  have hp : Continuous p := continuous_finiteCodeProjection 1 e z z.continuous
  let U := {q : P × (I × I) | dist (p q.2.1) (p q.2.2) < r ∨
    ¬ Step q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2}
  have hU : IsOpen U := by
    have hTree : IsClosed {q : P × (I × I) | finiteTreeSame 1 q.1.1 q.2.1 q.2.2} :=
      (isClosed_finiteTreeSame 1).preimage
        (show Continuous (fun q : P × (I × I) => (q.1.1, q.2)) by fun_prop)
    have hLabel : Continuous (fun q : P × (I × I) =>
        circleLabelCost 1 q.1.2.1 q.2.1 q.2.2) :=
      (continuous_circleLabelCost 1).comp
        (show Continuous (fun q : P × (I × I) => (q.1.2.1, q.2)) by fun_prop)
    exact (isOpen_lt ((hp.comp continuous_snd.fst).dist (hp.comp continuous_snd.snd))
      continuous_const).union (hTree.union (isClosed_le hLabel continuous_fst.snd.snd)).isOpen_compl
  have hmem : {(e, z, (0 : ℝ))} ×ˢ (univ : Set (I × I)) ⊆ U := by
    rintro ⟨v, s, t⟩ ⟨hv, _⟩
    obtain rfl : v = (e, z, (0 : ℝ)) := hv
    exact or_iff_not_imp_left.mpr fun hn h => hn ((step_zero h).trans_lt hr)
  obtain ⟨u, v, hu, _, heu, hv, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hU hmem
  have hT := hE.prodMk_nhds (hZ.prodMk_nhds ha)
  filter_upwards [hT.eventually (hu.mem_nhds (heu (mem_singleton _)))] with n hn
  intro s t h
  exact (hUV (show ((E n, Z n, a n), s, t) ∈ u ×ˢ v from
    ⟨hn, hv (mem_univ _)⟩)).resolve_right (not_not.mpr h)

/-- The discrete walk may have arbitrarily many edges. Only distances from
its initial point enter this estimate. -/
theorem chain_in_limit_ball (hE : Tendsto E atTop (𝓝 e)) (hZ : Tendsto Z atTop (𝓝 z))
    (ha : Tendsto a atTop (𝓝 0))
    {d : C(I × I, ℝ)} {D : ℕ → C(I × I, ℝ)} (hD : Tendsto D atTop (𝓝 d))
    {s t : I} {b : ℝ} (hb : d (s, t) < b)
    (hWalk : ∀ᶠ n in atTop, ∃ (N : ℕ) (g : ℕ → I), g 0 = s ∧ g N = t ∧
      (∀ i ≤ N, D n (s, g i) ≤ D n (s, t) + a n) ∧
      ∀ i < N, Step (E n) (Z n) (a n) (g i) (g (i + 1)))
    {r : ℝ} (hr : 0 < r) :
    SmallChain (finiteCodeProjection 1 e z) {u | d (s, u) < b} r s t := by
  have hsmall := steps_small hE hZ ha hr
  have hErr : Tendsto (fun n => 2 * dist (D n) d + a n) atTop (𝓝 0) := by
    simpa only [dist_self, mul_zero, zero_add] using
      ((hD.dist (tendsto_const_nhds (x := d))).const_mul (2 : ℝ)).add ha
  obtain ⟨n, ⟨hn, N, g, h₀, hN, hdist, hStep⟩, hn'⟩ :=
    ((hsmall.and hWalk).and (hErr.eventually (gt_mem_nhds (sub_pos.mpr hb)))).exists
  refine ⟨N, g, h₀, hN, ?_, fun i hi => hn _ _ (hStep i hi)⟩
  intro i hi
  have h₁ := ContinuousMap.dist_apply_le_dist (f := D n) (g := d) (s, g i)
  have h₂ := ContinuousMap.dist_apply_le_dist (f := D n) (g := d) (s, t)
  rw [Real.dist_eq, abs_le] at h₁ h₂
  change d (s, g i) < b
  linarith only [h₁.1, h₂.2, hdist i hi, hn']

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.LimitComparison
