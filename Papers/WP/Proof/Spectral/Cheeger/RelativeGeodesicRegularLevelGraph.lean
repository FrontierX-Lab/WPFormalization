import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! The local regular-level graph and its oriented sides in a Fermi
parameter plane. The level may be subtracted from the function, or kept
as the value at the original regular point. -/

noncomputable section
set_option autoImplicit false

open Filter Set
open scoped Topology ContDiff

namespace WP.Spectral.RelativeGeodesic

private theorem real_clm_invertible (L : ℝ →L[ℝ] ℝ) (hL : L 1 ≠ 0) :
    L.IsInvertible := by
  have h (x : ℝ) : L x = x * L 1 := by
    simpa only [smul_eq_mul, mul_one] using L.map_smul x 1
  refine ContinuousLinearMap.IsInvertible.of_inverse
    (g := (ContinuousLinearMap.id ℝ ℝ).smulRight (L 1)⁻¹) ?_ ?_
  · apply ContinuousLinearMap.ext
    intro x
    change L (x * (L 1)⁻¹) = x
    rw [h, mul_assoc, inv_mul_cancel₀ hL, mul_one]
  · apply ContinuousLinearMap.ext
    intro x
    change L x * (L 1)⁻¹ = x
    rw [h, mul_assoc, mul_inv_cancel₀ hL, mul_one]

private theorem radialDerivative_of_fderiv_pos {f : ℝ × ℝ → ℝ} {r t : ℝ}
    (h : 0 < fderiv ℝ f (t, r) (0, 1)) :
    deriv (fun s => f (t, s)) r = fderiv ℝ f (t, r) (0, 1) := by
  have hd : DifferentiableAt ℝ f (t, r) := by
    by_contra h'
    rw [fderiv_zero_of_not_differentiableAt h', zero_apply] at h
    exact (lt_irrefl 0) h
  have hl : HasDerivAt (fun s : ℝ => (t, s)) (0, 1) r :=
    (hasDerivAt_const r t).prodMk (hasDerivAt_id r)
  have hh := hd.hasFDerivAt.comp_hasDerivAt r hl
  exact hh.deriv

/-- A local C¹ level set whose radial derivative is positive is a graph.
The graph is extended continuously to the whole angular line for use in
the graph tube. Its upper side is exactly the strict superlevel set in
the small rectangle. Coordinates here are (angle, radius), with the
positive radial vector `(0, 1)`. -/
theorem exists_regular_level_graph
    (f : ℝ × ℝ → ℝ) (r₀ t₀ : ℝ)
    (hf : ContDiffAt ℝ 1 f (t₀, r₀))
    (hrad : 0 < fderiv ℝ f (t₀, r₀) (0, 1)) :
    ∃ (g : ℝ → ℝ) (δ ε : ℝ), 0 < δ ∧ 0 < ε ∧ Continuous g ∧
      ContDiffAt ℝ 1 g t₀ ∧ g t₀ = r₀ ∧
      (∀ t ∈ Metric.ball t₀ δ, g t ∈ Metric.ball r₀ ε) ∧
      ∀ t ∈ Metric.ball t₀ δ, ∀ r ∈ Metric.ball r₀ ε,
        (f (t, r) = f (t₀, r₀) ↔ r = g t) ∧
        (f (t₀, r₀) < f (t, r) ↔ g t < r) := by
  let L : ℝ →L[ℝ] ℝ := fderiv ℝ f (t₀, r₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ
  have hinv : L.IsInvertible := real_clm_invertible L hrad.ne'
  let ψ := hf.implicitFunction (by norm_num) hinv
  have hψ : ContDiffAt ℝ 1 ψ t₀ := hf.contDiffAt_implicitFunction (by norm_num) hinv
  have hψ₀ : ψ t₀ = r₀ := hf.implicitFunction_apply_self (by norm_num) hinv
  have hlevel : ∀ᶠ t in 𝓝 t₀, f (t, ψ t) = f (t₀, r₀) :=
    hf.eventually_apply_implicitFunction (by norm_num) hinv
  have hradCont : ContinuousAt (fun p => fderiv ℝ f p (0, 1)) (t₀, r₀) :=
    (hf.continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
  have hP : ∀ᶠ p in 𝓝 (t₀, r₀), 0 < fderiv ℝ f p (0, 1) :=
    hradCont.eventually (Ioi_mem_nhds hrad)
  obtain ⟨ε, he, hε⟩ := Metric.mem_nhds_iff.mp hP
  obtain ⟨U, hU, hUSmooth⟩ := hψ.contDiffOn (by rfl : (1 : ℕ∞ω) ≤ 1) (by simp)
  have hNear : ∀ᶠ t in 𝓝 t₀, t ∈ U ∧ ψ t ∈ Metric.ball r₀ ε ∧
      f (t, ψ t) = f (t₀, r₀) := by
    have hψnear : ∀ᶠ t in 𝓝 t₀, ψ t ∈ Metric.ball r₀ ε := by
      apply hψ.continuousAt
      rw [hψ₀]
      exact Metric.ball_mem_nhds _ he
    have hU' : ∀ᶠ t in 𝓝 t₀, t ∈ U := hU
    exact hU'.and (hψnear.and hlevel)
  obtain ⟨τ, ht, hτ⟩ := Metric.mem_nhds_iff.mp hNear
  let δ := min (τ / 2) (ε / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have ha : t₀ - δ ≤ t₀ + δ := by linarith
  let clip : ℝ → ℝ := fun t => min (t₀ + δ) (max (t₀ - δ) t)
  let g := ψ ∘ clip
  have hclip (t : ℝ) : clip t ∈ Icc (t₀ - δ) (t₀ + δ) :=
    ⟨le_min ha (le_max_left _ _), min_le_left _ _⟩
  have hτIcc : Icc (t₀ - δ) (t₀ + δ) ⊆ Metric.ball t₀ τ := by
    intro t hI
    change dist t t₀ < τ
    rw [Real.dist_eq, abs_lt]
    have hδτ : δ ≤ τ / 2 := min_le_left _ _
    exact ⟨by linarith [hI.1], by linarith [hI.2]⟩
  have hgCont : Continuous g := by
    have hψcont : ContinuousOn ψ (Icc (t₀ - δ) (t₀ + δ)) :=
      hUSmooth.continuousOn.mono (fun t hv => (hτ (hτIcc hv)).1)
    have hc : Continuous clip := by unfold clip; fun_prop
    exact continuousOn_univ.mp (hψcont.comp hc.continuousOn (fun t _ => hclip t))
  have hgEq {t : ℝ} (ht : t ∈ Metric.ball t₀ δ) : g t = ψ t := by
    change dist t t₀ < δ at ht
    rw [Real.dist_eq, abs_lt] at ht
    have hl : t₀ - δ ≤ t := by linarith [ht.1]
    have hu : t ≤ t₀ + δ := by linarith [ht.2]
    simp only [g, Function.comp_apply, clip, max_eq_right hl, min_eq_right hu]
  have hballδτ : Metric.ball t₀ δ ⊆ Metric.ball t₀ τ :=
    Metric.ball_subset_ball (by linarith [min_le_left (τ / 2) (ε / 2)])
  have hballδε : Metric.ball t₀ δ ⊆ Metric.ball t₀ ε :=
    Metric.ball_subset_ball (by linarith [min_le_right (τ / 2) (ε / 2)])
  have hgDiff : ContDiffAt ℝ 1 g t₀ := hψ.congr_of_eventuallyEq
    (Filter.Eventually.mono (Metric.ball_mem_nhds t₀ hδ : ∀ᶠ t in 𝓝 t₀,
      t ∈ Metric.ball t₀ δ) fun _ ht => hgEq ht)
  refine ⟨g, δ, ε, hδ, he, hgCont, hgDiff,
    (hgEq (Metric.mem_ball_self hδ)).trans hψ₀, ?_, ?_⟩
  · intro t ht
    rw [hgEq ht]
    exact (hτ (hballδτ ht)).2.1
  · intro t ht r hr
    rw [hgEq ht, ← (hτ (hballδτ ht)).2.2]
    have hmono : StrictMonoOn (fun s => f (t, s)) (Metric.ball r₀ ε) := by
      apply strictMonoOn_of_deriv_pos (convex_ball _ _)
      · apply ContinuousOn.congr _ (fun _ _ => rfl)
        exact continuousOn_of_forall_continuousAt fun s hs => by
          have hpos := hε (show (t, s) ∈ Metric.ball (t₀, r₀) ε by
            simpa only [Metric.mem_ball, Prod.dist_eq, max_lt_iff] using
              And.intro (hballδε ht) hs)
          change 0 < fderiv ℝ f (t, s) (0, 1) at hpos
          have hd : DifferentiableAt ℝ f (t, s) := by
            by_contra h'
            rw [fderiv_zero_of_not_differentiableAt h', zero_apply] at hpos
            exact (lt_irrefl 0) hpos
          exact hd.continuousAt.comp ((continuousAt_const).prodMk continuousAt_id)
      · intro s hs
        have hpos := hε (show (t, s) ∈ Metric.ball (t₀, r₀) ε by
          simpa only [Metric.mem_ball, Prod.dist_eq, max_lt_iff] using
            And.intro (hballδε ht) (interior_subset hs))
        change 0 < fderiv ℝ f (t, s) (0, 1) at hpos
        rw [radialDerivative_of_fderiv_pos hpos]
        exact hpos
    have hgmem := (hτ (hballδτ ht)).2.1
    exact ⟨⟨fun e => hmono.injOn hr hgmem e, fun e => congrArg (fun s => f (t, s)) e⟩,
      hmono.lt_iff_lt hgmem hr⟩

/-- Work in a uniform narrow strip centered at the regular graph, so its
two radial half-strips are ready to serve as the sides of a Fermi tube. -/
theorem exists_regular_level_graph_tube
    (f : ℝ × ℝ → ℝ) (r₀ t₀ : ℝ)
    (hf : ContDiffAt ℝ 1 f (t₀, r₀))
    (hrad : 0 < fderiv ℝ f (t₀, r₀) (0, 1)) :
    ∃ (g : ℝ → ℝ) (δ ε : ℝ), 0 < δ ∧ 0 < ε ∧ Continuous g ∧
      ContDiffAt ℝ 1 g t₀ ∧ g t₀ = r₀ ∧
      ∀ t ∈ Metric.ball t₀ δ, ∀ s ∈ Metric.ball (0 : ℝ) ε,
        (f (t, g t + s) = f (t₀, r₀) ↔ s = 0) ∧
        (f (t₀, r₀) < f (t, g t + s) ↔ 0 < s) := by
  obtain ⟨g, δ, ε, hd, he, hcont, hdiff, hzero, _, hGraph⟩ :=
    exists_regular_level_graph f r₀ t₀ hf hrad
  have hNear : ∀ᶠ t in 𝓝 t₀,
      t ∈ Metric.ball t₀ δ ∧ g t ∈ Metric.ball r₀ (ε / 2) := by
    have ht : ∀ᶠ t in 𝓝 t₀, t ∈ Metric.ball t₀ δ := Metric.ball_mem_nhds t₀ hd
    have hg : ∀ᶠ t in 𝓝 t₀, g t ∈ Metric.ball r₀ (ε / 2) := by
      apply hcont.continuousAt
      rw [hzero]
      exact Metric.ball_mem_nhds r₀ (by positivity)
    exact ht.and hg
  obtain ⟨d, hd', hNear'⟩ := Metric.mem_nhds_iff.mp hNear
  refine ⟨g, d, ε / 2, hd', by positivity, hcont, hdiff, hzero, ?_⟩
  intro t ht s hs
  have hts : g t + s ∈ Metric.ball r₀ ε := by
    have hst : dist (g t + s) (g t) = dist s 0 := by
      rw [add_comm (g t) s]
      simpa only [zero_add] using dist_add_right s 0 (g t)
    have h₁ : dist s 0 < ε / 2 := hs
    have h₂ : dist (g t) r₀ < ε / 2 := (hNear' ht).2
    change dist (g t + s) r₀ < ε
    linarith [dist_triangle (g t + s) (g t) r₀]
  rcases hGraph t (hNear' ht).1 (g t + s) hts with ⟨hEq, hLt⟩
  constructor
  · rw [hEq]
    constructor <;> intro h <;> linarith
  · rw [hLt]
    constructor <;> intro h <;> linarith

/-- The regular-level graph in the native order (radius, angle), with
either sign of the radial derivative. The factor `sign` fixes the
orientation of the two sides of the genuine graph tube. -/
theorem exists_regular_radial_level_graph_tube
    (u : ℝ × ℝ → ℝ) (r₀ t₀ : ℝ)
    (hu : ContDiffAt ℝ 1 u (r₀, t₀))
    (hrad : fderiv ℝ u (r₀, t₀) (1, 0) ≠ 0) :
    ∃ (g : ℝ → ℝ) (δ ε sign : ℝ), 0 < δ ∧ 0 < ε ∧
      (sign = 1 ∨ sign = -1) ∧ Continuous g ∧
      ContDiffAt ℝ 1 g t₀ ∧ g t₀ = r₀ ∧
      ∀ t ∈ Metric.ball t₀ δ, ∀ s ∈ Metric.ball (0 : ℝ) ε,
        (u (g t + s, t) = u (r₀, t₀) ↔ s = 0) ∧
        (0 < sign * (u (g t + s, t) - u (r₀, t₀)) ↔ 0 < s) := by
  let E := ContinuousLinearEquiv.prodComm ℝ ℝ ℝ
  have hE (x y : ℝ) : E (x, y) = (y, x) := rfl
  let f : ℝ × ℝ → ℝ := u ∘ E
  have hf : ContDiffAt ℝ 1 f (t₀, r₀) :=
    hu.comp (t₀, r₀) E.contDiff.contDiffAt
  have he : fderiv ℝ f (t₀, r₀) (0, 1) = fderiv ℝ u (r₀, t₀) (1, 0) := by
    have h := hu.differentiableAt_one.hasFDerivAt.comp (t₀, r₀)
      E.toContinuousLinearMap.hasFDerivAt
    exact DFunLike.congr_fun h.fderiv (0, 1)
  rcases lt_or_gt_of_ne hrad with hn | hp
  · have hfn : ContDiffAt ℝ 1 (fun p => -f p) (t₀, r₀) := hf.neg
    have hfd : fderiv ℝ (fun p => -f p) (t₀, r₀) =
        -fderiv ℝ f (t₀, r₀) := hf.differentiableAt_one.hasFDerivAt.neg.fderiv
    have hpos : 0 < fderiv ℝ (fun p => -f p) (t₀, r₀) (0, 1) := by
      rw [hfd, neg_apply, he]
      exact neg_pos.mpr hn
    obtain ⟨g, δ, ε, hd, he', hcont, hdiff, hz, hGraph⟩ :=
      exists_regular_level_graph_tube (fun p => -f p) r₀ t₀ hfn hpos
    refine ⟨g, δ, ε, -1, hd, he', Or.inr rfl, hcont, hdiff, hz, ?_⟩
    intro t ht s hs
    simpa only [f, Function.comp_apply, hE, neg_inj, neg_lt_neg_iff, neg_mul, one_mul,
      neg_sub, sub_pos] using hGraph t ht s hs
  · obtain ⟨g, δ, ε, hd, he', hcont, hdiff, hz, hGraph⟩ :=
      exists_regular_level_graph_tube f r₀ t₀ hf (he.symm ▸ hp)
    refine ⟨g, δ, ε, 1, hd, he', Or.inl rfl, hcont, hdiff, hz, ?_⟩
    intro t ht s hs
    simpa only [f, Function.comp_apply, hE, one_mul, sub_pos] using hGraph t ht s hs

end WP.Spectral.RelativeGeodesic
