import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeLimitVolume

/-! Volume comparison for the exact unit-duration Brownian quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory Set Filter
open scoped Topology unitInterval ENNReal
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.LimitComparison
open WP.V5.Brownian.TangentCoding

variable {e z : C(ℝ, ℝ)} {r δ : ℝ}

/-- A label modulus alone gives a lower bound on the mass of every ball.
The interval chosen always has full length δ, including at the endpoints. -/
theorem projection_volume_lower (e : C(ℝ, ℝ)) (hr : 0 < r) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hZ : ∀ s t : I, |(s : ℝ) - t| ≤ δ → |z s - z t| ≤ r / 3) (x : I) :
    δ ≤ (volume : Measure I).real ((finiteCodeProjection 1 e z) ⁻¹'
      Metric.ball (finiteCodeProjection 1 e z x) r) := by
  let l : ℝ := min (x : ℝ) (1 - δ)
  have h₀ : 0 ≤ l := le_min x.property.1 (sub_nonneg.mpr hδ')
  have h₁ : l + δ ≤ 1 := by unfold l; linarith [min_le_right (x : ℝ) (1 - δ)]
  have hxl : l ≤ (x : ℝ) := min_le_left _ _
  have hxu : (x : ℝ) ≤ l + δ := by
    rw [← sub_le_iff_le_add]
    exact le_min (sub_le_self _ hδ.le) (by linarith [x.property.2])
  let a : I := ⟨l, h₀, by linarith⟩
  let b : I := ⟨l + δ, by positivity, h₁⟩
  have hmass : (volume : Measure I).real (Icc a b) = δ := by
    rw [measureReal_def, unitInterval.volume_Icc]
    change (ENNReal.ofReal (l + δ - l)).toReal = δ
    rw [add_sub_cancel_left, ENNReal.toReal_ofReal hδ.le]
  apply hmass.symm.le.trans
  refine measureReal_mono ?_
  intro y hy
  have hyl : l ≤ (y : ℝ) := hy.1
  have hyu : (y : ℝ) ≤ l + δ := hy.2
  have hmin : intervalLabelCost z y x < r := by
    obtain ⟨u, hu, hmu⟩ := isCompact_uIcc.exists_isMinOn
      (show (uIcc (y : ℝ) (x : ℝ)).Nonempty from nonempty_uIcc) z.continuous.continuousOn
    have hul : l ≤ u := (le_min hyl hxl).trans hu.1
    have huu : u ≤ l + δ := hu.2.trans (max_le hyu hxu)
    let t : I := ⟨u, h₀.trans hul, huu.trans h₁⟩
    have hy' : z y - z u ≤ r / 3 := (abs_le.mp (hZ y t
      (show |(y : ℝ) - u| ≤ δ by rw [abs_le]; constructor <;> linarith))).2
    have hx' : z x - z u ≤ r / 3 := (abs_le.mp (hZ x t
      (show |(x : ℝ) - u| ≤ δ by rw [abs_le]; constructor <;> linarith))).2
    have hinf : z u ≤ sInf (z '' uIcc (y : ℝ) (x : ℝ)) := by
      apply le_csInf ⟨_, mem_image_of_mem _ hu⟩
      rintro _ ⟨w, hw, rfl⟩
      exact hmu hw
    change z y + z x - 2 * sInf (z '' uIcc (y : ℝ) (x : ℝ)) < r
    linarith only [hr, hy', hx', hinf]
  have hd := codeProjection_dist_le (finiteTreeSame 1 e) (finiteCost 1 z)
    (fun _ _ => ENNReal.ofReal_ne_top) y x
  rw [finiteCost, ENNReal.toReal_ofReal (circleLabelCost_nonneg 1 z z.continuous y x)] at hd
  exact (hd.trans (circleLabelCost_le_interval 1 z y x)).trans_lt hmin

theorem projection_dist_le_of_walk
    {E Z : ℕ → C(ℝ, ℝ)} {a : ℕ → ℝ}
    (hE : Tendsto E atTop (𝓝 e)) (hZ : Tendsto Z atTop (𝓝 z))
    (ha : Tendsto a atTop (𝓝 0)) {d : C(I × I, ℝ)} {D : ℕ → C(I × I, ℝ)}
    (hD : Tendsto D atTop (𝓝 d))
    (htri : ∀ x y t : I, d (x, t) ≤ d (x, y) + d (y, t))
    (hupper : ∀ x y : I, d (x, y) ≤
      dist (finiteCodeProjection 1 e z x) (finiteCodeProjection 1 e z y))
    {s t : I} {b : ℝ} (hb : d (s, t) < b)
    (hWalk : ∀ᶠ n in atTop, ∃ (N : ℕ) (g : ℕ → I), g 0 = s ∧ g N = t ∧
      (∀ i ≤ N, D n (s, g i) ≤ D n (s, t) + a n) ∧
      ∀ i < N, Step (E n) (Z n) (a n) (g i) (g (i + 1)))
    (hr : 0 < r) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hMod : ∀ x y : I, |(x : ℝ) - y| ≤ δ → |z x - z y| ≤ r / 3) :
    dist (finiteCodeProjection 1 e z s) (finiteCodeProjection 1 e z t) ≤
      3 * ((volume : Measure I).real {u | d (s, u) < b + r} / δ + 1) * r := by
  apply dist_le_of_chain_volume (chain_in_limit_ball hE hZ ha hD hb hWalk hr) hr
    (continuous_finiteCodeProjection 1 e z z.continuous).measurable hδ
    (fun y _ => projection_volume_lower e hr hδ hδ' hMod y)
  intro y hy u hu
  change d (s, y) < b at hy
  change dist (finiteCodeProjection 1 e z u) (finiteCodeProjection 1 e z y) < r at hu
  rw [dist_comm] at hu
  exact (htri s y u).trans_lt (add_lt_add hy ((hupper y u).trans_lt hu))

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.LimitComparison
