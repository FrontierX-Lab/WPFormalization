import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualRawProjectedBallGP
import Papers.WP.Proof.Geometry.ProperGHPForgetGP
import Papers.WP.Proof.Geometry.ProperGPBallMass
import Mathlib.Topology.Algebra.Module.Cardinality

/-! The exact finite-window depth bound transfers every suitable
sequential projected GHP limit to the raw GP limit on those surfaces. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
open Set Metric Filter MeasureTheory WP.V5.MeasuredGeometry
open scoped Topology NNReal ENNReal MatrixGroups UpperHalfPlane

namespace WP.V5.Brownian

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Spectral.ActualFilledNormal WP.V5.MeasuredGeometry.CompactBallRestriction

private theorem dense_null_spheres (X : ProperPointedMeasured) :
    Dense {s : ℝ | X.measure (sphere X.root s) = 0} := by
  classical
  have hD : Measurable (fun x : X => dist x X.root) :=
    continuous_id.dist continuous_const |>.measurable
  have hC := Measure.countable_meas_level_set_pos (μ := X.measure) hD
  have hN : {s : ℝ | X.measure (sphere X.root s) ≠ 0}.Countable := by
    simpa only [sphere, pos_iff_ne_zero] using hC
  simpa only [Set.compl_ofPred,not_ne_iff] using Set.Countable.dense_compl ℝ hN

private theorem annulus_real_ae_bound (X : ProperPointedMeasured) (u v : ℝ) (h : u ≤ v) :
    (X.measure (closedBall X.root v \ closedBall X.root u)).toReal =
      (X.measure (closedBall X.root v)).toReal - (X.measure (closedBall X.root u)).toReal := by
  have h₁ := (isCompact_closedBall X.root v).measure_lt_top (μ := X.measure)
  have h₂ := (isCompact_closedBall X.root u).measure_lt_top (μ := X.measure)
  have he := measure_inter_add_sdiff (μ := X.measure) (closedBall X.root v)
    (isClosed_closedBall (x := X.root) (ε := u)).measurableSet
  rw [inter_eq_right.mpr (closedBall_subset_closedBall h)] at he
  have hFin : X.measure (closedBall X.root v \ closedBall X.root u) ≠ ⊤ :=
    ne_top_of_le_ne_top h₁.ne (measure_mono sdiff_subset)
  have hReal := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_add h₂.ne hFin] at hReal
  linarith only [hReal]

/-- On any sequence of the actual surfaces, a limiting local projected
law with a bounded scaled root depth gives the untrimmed local GP
convergence. The only geometric estimate is the actual canonical
projection's exponential cusp tail in a finite projected window. -/
theorem actual_untrimmed_localGP_of_projected_GHP
    (Γ : ℕ → Subgroup SL(2,ℝ)) [∀ n, DiscreteTopology (Γ n)] [∀ n, IsCancelSMul (Γ n) ℍ]
    (o : ∀ n, OrbitSurface (Γ n))
    (T : ∀ n, OrbitSurface (Γ n) → OrbitSurface (Γ n))
    (hT : ∀ n, Measurable (T n)) (hCan : ∀ n, IsUnitCuspProjector (Γ n) (T n))
    (hC : ∀ n, IsClosed (range (T n)))
    (hMass : ∀ n, IsLocallyFiniteMeasure ((OrbitSurface.area (Γ n)).map (T n)))
    (L : ℕ → ℝ) (hL : ∀ n, 0 < L n) (hScale : Tendsto L atTop atTop)
    (Z : ProperPointedMeasured)
    (hDepth : ∀ᶠ n in atTop, (L n)⁻¹ * dist (o n) (T n (o n)) ≤ 1) :
    let X (n : ℕ) := scaledFullAreaProper (Γ n) (o n) (L n) (hL n)
    let Y (n : ℕ) := scaleProper (L n)⁻¹ (inv_pos.mpr (hL n)) ((vWP*(L n)^4)⁻¹).toNNReal
      (properProjectedUnit (Γ n) (T n) (hC n) (hMass n) (o n))
    Tendsto (fun n => localGHP (Y n) Z) atTop (𝓝 0) →
      Tendsto (fun n => localGP (X n) Z) atTop (𝓝 0) := by
  intro X Y hY
  have hYgp : Tendsto (fun n => localGP (Y n) Z) atTop (𝓝 0) :=
    squeeze_zero (fun n => ProperZero.localGP_nonneg _ _) (fun n => localGP_le_localGHP _ _) hY
  let M (U : ProperPointedMeasured) (s : ℝ) := (U.measure (closedBall U.root s)).toReal
  have hRad {s : ℝ} (hs : 0 < s) (hsNull : Z.measure (sphere Z.root s) = 0) :
      Tendsto (fun n => M (Y n) s) atTop (𝓝 (M Z s)) := by
    let r := s.toNNReal
    have he : (r : ℝ) = s := Real.coe_toNNReal _ hs.le
    have hr : 0 < r := Real.toNNReal_pos.mpr hs
    have hN : NullRadialBoundary Z.toPointedMeasured r := by
      change Z.measure (sphere Z.root (r : ℝ)) = 0
      rwa [he]
    simpa only [M,he] using proper_ball_mass_tendsto_of_localGP Y Z hYgp r hr hN
  apply (localGP_iff_null_sphere_ball_convergence X Z).mpr
  intro r hr hNull
  have hZgp := (localGP_iff_null_sphere_ball_convergence Y Z).mp hYgp r hr hNull
  apply tendsto_order.mpr
  refine ⟨fun c hc => Eventually.of_forall (fun n => hc.trans_le (compact_gp_nonneg _ _)),?_⟩
  intro ε hε
  have hZNull : Z.measure (sphere Z.root (r : ℝ)) = 0 := hNull
  have hShellENN : Tendsto (fun κ : ℝ => Z.measure (radialShell Z.root r κ)) (𝓝[>]0) (𝓝 0) := by
    have hF : Z.measure (radialShell Z.root r 1) ≠ ⊤ := ne_top_of_le_ne_top
      (isCompact_closedBall Z.root ((r:ℝ)+2*1)).measure_lt_top.ne (measure_mono sdiff_subset)
    have h := tendsto_measure_biInter_gt (μ := Z.measure) (s := radialShell Z.root r) (a := 0)
      (fun _ _ => (isClosed_closedBall.measurableSet.diff isOpen_ball.measurableSet).nullMeasurableSet)
      (fun _ _ _ hh => radialShell_mono Z.root r hh) ⟨1,by norm_num,hF⟩
    simpa only [biInter_radialShell,hZNull,Function.comp_def] using h
  have hShell : Tendsto (fun κ : ℝ => (Z.measure (radialShell Z.root r κ)).toReal) (𝓝[>]0) (𝓝 0) := by
    simpa only [Function.comp_def,ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hShellENN
  let K := min ((r:ℝ)/4) (ε/8)
  have hK : 0 < K := lt_min (by positivity) (by positivity)
  have hPos : ∀ᶠ κ : ℝ in 𝓝[>] (0:ℝ), 0 < κ := self_mem_nhdsWithin
  have hNear : ∀ᶠ κ : ℝ in 𝓝[>] (0:ℝ), κ < K := nhdsWithin_le_nhds (Iio_mem_nhds hK)
  have hSmall : ∀ᶠ κ : ℝ in 𝓝[>] (0:ℝ), 0 < κ ∧ κ < K ∧
      (Z.measure (radialShell Z.root r κ)).toReal < ε/4 :=
    hPos.and (hNear.and (hShell.eventually (gt_mem_nhds (by positivity))))
  obtain ⟨κ,hκ,hκK,hκShell⟩ := hSmall.exists
  have hκr : κ < (r:ℝ)/4 := hκK.trans_le (min_le_left _ _)
  have hκε : κ < ε/8 := hκK.trans_le (min_le_right _ _)
  let δ := κ/4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨u,huN,hu₁,hu₂⟩ := (dense_null_spheres Z).exists_between
    (show (r:ℝ)-2*κ < (r:ℝ)-κ by linarith)
  obtain ⟨v,hvN,hv₁,hv₂⟩ := (dense_null_spheres Z).exists_between
    (show (r:ℝ)+κ < (r:ℝ)+2*κ by linarith)
  have hu : 0 < u := by linarith only [hu₁,hκr,show (0 : ℝ) < (r:ℝ) from hr]
  have hv : 0 < v := by linarith only [hv₁,hκ,show (0 : ℝ) < (r:ℝ) from hr]
  have huv : u ≤ v := by linarith only [hu₂,hv₁,hκ]
  have hLimitShell : M Z v - M Z u ≤ (Z.measure (radialShell Z.root r κ)).toReal := by
    change (Z.measure (closedBall Z.root v)).toReal - (Z.measure (closedBall Z.root u)).toReal ≤ _
    rw [←annulus_real_ae_bound Z u v huv]
    apply ENNReal.toReal_mono
      (ne_top_of_le_ne_top (isCompact_closedBall Z.root ((r:ℝ)+2*κ)).measure_lt_top.ne
        (measure_mono sdiff_subset))
    apply measure_mono
    intro x hx
    change dist x Z.root ≤ v ∧ ¬dist x Z.root ≤ u at hx
    change dist x Z.root ≤ (r:ℝ)+2*κ ∧ ¬dist x Z.root < (r:ℝ)-2*κ
    exact ⟨hx.1.trans hv₂.le,fun h => hx.2 (h.le.trans hu₁.le)⟩
  have hEst (n : ℕ) : ((Y n).measure (radialShell (Y n).root r δ)).toReal ≤ M (Y n) v - M (Y n) u := by
    change _ ≤ ((Y n).measure (closedBall (Y n).root v)).toReal -
      ((Y n).measure (closedBall (Y n).root u)).toReal
    rw [←annulus_real_ae_bound (Y n) u v huv]
    apply ENNReal.toReal_mono
      (ne_top_of_le_ne_top (isCompact_closedBall (Y n).root v).measure_lt_top.ne (measure_mono sdiff_subset))
    apply measure_mono
    intro x hx
    change dist x (Y n).root ≤ (r:ℝ)+2*δ ∧ ¬dist x (Y n).root < (r:ℝ)-2*δ at hx
    change dist x (Y n).root ≤ v ∧ ¬dist x (Y n).root ≤ u
    refine ⟨hx.1.trans (by dsimp [δ]; linarith only [hv₁,hκ]),fun h => hx.2 ?_⟩
    exact h.trans_lt (by dsimp [δ]; linarith only [hu₂,hκ])
  have hSmallShell := ((hRad hv hvN).sub (hRad hu huN)).eventually
    (gt_mem_nhds (show M Z v - M Z u < ε/4 from hLimitShell.trans_lt hκShell))
  obtain ⟨s,hsN,hs₁,_⟩ := (dense_null_spheres Z).exists_between
    (show 2*(r:ℝ)+1 < 2*(r:ℝ)+2 by linarith)
  have hs : 0 < s := by linarith only [hs₁,show (0:ℝ) ≤ (r:ℝ) from r.coe_nonneg]
  let m := M Z s + 1
  have hm : 0 < m := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
  have hLarge := (hRad hs hsN).eventually (gt_mem_nhds (lt_add_of_pos_right _ zero_lt_one : M Z s < m))
  have hExp : Tendsto (fun n => Real.exp (-(δ/2 * L n)) * m) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (hScale.const_mul_atTop (half_pos hδ)))).mul_const m
    simpa only [zero_mul,Function.comp_def] using h
  filter_upwards [hDepth,hLarge,hExp.eventually (Iio_mem_nhds (half_pos hδ)),
    hSmallShell,hZgp.eventually (Iio_mem_nhds (half_pos hε))] with n hn hnM hnExp hnShell hnZ
  have hMeasure : (Y n).measure (closedBall (Y n).root (2*(r:ℝ)+1)) ≤ ENNReal.ofReal m := by
    refine (measure_mono (closedBall_subset_closedBall hs₁.le)).trans ?_
    have hF := (isCompact_closedBall (Y n).root s).measure_lt_top (μ := (Y n).measure)
    rw [←ENNReal.ofReal_toReal hF.ne]
    exact ENNReal.ofReal_le_ofReal hnM.le
  have hBad : ENNReal.ofReal (Real.exp (-(δ/2/(L n)⁻¹))) *
      (Y n).measure (closedBall (Y n).root (2*(r:ℝ)+1)) ≤ ENNReal.ofReal (δ/2) := by
    rw [div_inv_eq_mul]
    calc
      _ ≤ ENNReal.ofReal (Real.exp (-(δ/2 * L n))) * ENNReal.ofReal m := by gcongr
      _ = ENNReal.ofReal (Real.exp (-(δ/2 * L n)) * m) := (ENNReal.ofReal_mul (Real.exp_nonneg _)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hnExp.le
  have hBound := actual_scaled_raw_ball_gp_le_projection_shell (Γ n) (o n) (T n) (hT n)
    (hCan n) (hC n) (hMass n) (L n)⁻¹ (inv_pos.mpr (hL n)) ((vWP*(L n)^4)⁻¹).toNNReal
    r δ hδ hn hBad
  have hTri := (Classical.compact_finite_rooted_gp ((X n).closedBall r) ((Y n).closedBall r)
    (Z.closedBall r)).2.2.1
  change compactGP ((X n).closedBall r).toPointedMeasured (Z.closedBall r).toPointedMeasured < ε
  change compactGP ((Y n).closedBall r).toPointedMeasured (Z.closedBall r).toPointedMeasured < ε/2 at hnZ
  have hRaw : compactGP ((X n).closedBall r).toPointedMeasured ((Y n).closedBall r).toPointedMeasured ≤
      2*δ + (M (Y n) v - M (Y n) u) := hBound.trans (add_le_add_right (hEst n) _)
  change M (Y n) v - M (Y n) u < ε/4 at hnShell
  dsimp only [δ] at hRaw
  linarith only [hTri,hRaw,hnZ,hnShell,hκε,hε]

end WP.V5.Brownian
