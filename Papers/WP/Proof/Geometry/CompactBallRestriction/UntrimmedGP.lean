import Papers.WP.Proof.Geometry.CompactBallRestriction.ProperGP
import Papers.WP.Proof.Geometry.CompactBallRestriction.ShellLimit
import Papers.WP.Proof.Geometry.RootedGPProjectionTransport
import Papers.WP.Proof.Geometry.Classical.FiniteRootedGHP

/-! The untrimmed ball restriction from the proof of Theorem 21.1.
A compact GHP limit controls the moving projected shell, so a vanishing
whole-space GP error also vanishes on balls at a null limiting radius. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
open Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology

namespace WP.V5.MeasuredGeometry.CompactBallRestriction

private theorem shell_mass_toReal_add_inner (X : CompactPointedMeasured) (r δ : ℝ) (hδ : 0≤δ) :
    (X.measure (radialShell X.root r δ)).toReal + (X.measure (ball X.root (r-2*δ))).toReal =
      (X.measure (closedBall X.root (r+2*δ))).toReal := by
  have hsub : ball X.root (r-2*δ) ⊆ closedBall X.root (r+2*δ) := by
    intro x hx
    change dist x X.root < r-2*δ at hx
    change dist x X.root ≤ r+2*δ
    linarith
  have h := measure_inter_add_sdiff (μ := X.measure) (closedBall X.root (r+2*δ))
    (isOpen_ball (x:=X.root) (ε:=r-2*δ)).measurableSet
  rw [inter_eq_right.mpr hsub] at h
  rw [← h, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), add_comm]
  rfl

private theorem shell_mass_toReal_le_of_compactGHP_lt (X Y : CompactPointedMeasured)
    (r δ : ℝ) (hδ : 0<δ) (hCost : compactGHP X.toPointedMeasured Y.toPointedMeasured < δ) :
    (X.measure (radialShell X.root r δ)).toReal ≤
      (Y.measure (radialShell Y.root r (3*δ))).toReal + 2*δ := by
  have hRev : compactGHP Y.toPointedMeasured X.toPointedMeasured < δ := by
    rw [← (Classical.compact_finite_rooted_ghp X Y X).2.1]
    exact hCost
  have hOuter : X.measure (closedBall X.root (r+2*δ)) ≤
      Y.measure (closedBall Y.root (r+2*(3*δ))) + ENNReal.ofReal δ := by
    refine (RadialClass.ball_mass_le_of_compactGHP_lt X Y (r+2*δ) δ hδ hCost).trans ?_
    apply add_le_add_left
    exact measure_mono (closedBall_subset_closedBall (by linarith))
  have hInner : Y.measure (ball Y.root (r-2*(3*δ))) ≤
      X.measure (ball X.root (r-2*δ)) + ENNReal.ofReal δ := by
    have h₁ : ball Y.root (r-2*(3*δ)) ⊆ closedBall Y.root (r-5*δ) := by
      intro x hx
      change dist x Y.root < _ at hx
      change dist x Y.root ≤ _
      linarith
    have h₂ : closedBall X.root (r-5*δ+2*δ) ⊆ ball X.root (r-2*δ) := by
      intro x hx
      change dist x X.root ≤ _ at hx
      change dist x X.root < _
      linarith
    exact (measure_mono h₁).trans
      ((RadialClass.ball_mass_le_of_compactGHP_lt Y X (r-5*δ) δ hδ hRev).trans
        (add_le_add_left (measure_mono h₂) _))
  have hOuterReal := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,ENNReal.ofReal_ne_top⟩) hOuter
  have hInnerReal := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,ENNReal.ofReal_ne_top⟩) hInner
  rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hδ.le] at hOuterReal hInnerReal
  linarith only [hOuterReal,hInnerReal,shell_mass_toReal_add_inner X r δ hδ.le,
    shell_mass_toReal_add_inner Y r (3*δ) (by positivity)]

/-- The compact limit of projected area also controls the GP limits of
the original full-area balls at every null limiting radius. -/
theorem untrimmed_ball_gp_of_projected_ghp
    (X : ℕ → ProperPointedMeasured) [∀ n, IsFiniteMeasure (X n).measure]
    (Y : ℕ → CompactPointedMeasured) (Z : CompactPointedMeasured)
    (r : ℝ≥0) (hNull : NullRadialBoundary Z.toPointedMeasured r)
    (hRaw : Tendsto (fun n => compactGP (X n).toPointedMeasured (Y n).toPointedMeasured) atTop (𝓝 0))
    (hTrim : Tendsto (fun n => compactGHP (Y n).toPointedMeasured Z.toPointedMeasured) atTop (𝓝 0)) :
    Tendsto (fun n => compactGP ((X n).closedBall r).toPointedMeasured
      (Z.toProper.closedBall r).toPointedMeasured) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun c hc => Eventually.of_forall (fun n => hc.trans_le (compact_gp_nonneg _ _)),?_⟩
  intro ε hε
  have hShell : Tendsto (fun κ : ℝ => (Z.measure (radialShell Z.root r κ)).toReal) (𝓝[>]0) (𝓝 0) := by
    simpa only [Function.comp_def,ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
        (radialShell_mass_tendsto_zero Z.measure Z.root r hNull)
  have hFactor : Tendsto (fun κ : ℝ => 2*κ) (𝓝[>] 0) (𝓝 (2*0)) :=
    (continuous_const.mul continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hBudget : Tendsto (fun κ : ℝ => 2*κ + 2*(Z.measure (radialShell Z.root r κ)).toReal)
      (𝓝[>]0) (𝓝 0) := by
    simpa only [mul_zero,add_zero] using hFactor.add (tendsto_const_nhds.mul hShell)
  have hPos : ∀ᶠ κ : ℝ in 𝓝[>] 0, 0<κ := self_mem_nhdsWithin
  obtain ⟨κ,hκ,hSmall⟩ := (hPos.and (hBudget.eventually (Iio_mem_nhds hε))).exists
  let δ := κ/3
  have hδ : 0<δ := div_pos hκ (by norm_num)
  have he : 3*δ = κ := by dsimp [δ]; ring
  filter_upwards [hRaw.eventually (Iio_mem_nhds hδ),hTrim.eventually (Iio_mem_nhds hδ)] with n hn hm
  let _ : IsFiniteMeasure (Y n).toProper.measure := (Y n).finite
  let _ : IsFiniteMeasure Z.toProper.measure := Z.finite
  have h₁ := compactGP_ball_le_of_compactGP_lt (X n) (Y n).toProper r δ hδ hn
  have h₂ := compactGP_ball_le_of_compactGP_lt (Y n).toProper Z.toProper r δ hδ
    ((CompactMeasuredComparison.compactGP_le_compactGHP (Y n) Z).trans_lt hm)
  have h₃ := shell_mass_toReal_le_of_compactGHP_lt (Y n) Z r δ hδ hm
  rw [he] at h₃
  have h₄ := ENNReal.toReal_mono (measure_ne_top Z.measure _)
    (measure_mono (μ:=Z.measure) (radialShell_mono Z.root r (show δ ≤ κ by dsimp [δ]; linarith)))
  have hTri := (Classical.compact_finite_rooted_gp ((X n).closedBall r)
    ((Y n).toProper.closedBall r) (Z.toProper.closedBall r)).2.2.1
  change compactGP (closedBallSpace (X n).toPointedMeasured r) (closedBallSpace Z.toPointedMeasured r) ≤
    compactGP (closedBallSpace (X n).toPointedMeasured r) (closedBallSpace (Y n).toPointedMeasured r) +
      compactGP (closedBallSpace (Y n).toPointedMeasured r) (closedBallSpace Z.toPointedMeasured r) at hTri
  change compactGP (closedBallSpace (X n).toPointedMeasured r) (closedBallSpace Z.toPointedMeasured r) < ε
  change 2*κ + 2*(Z.measure (radialShell Z.root r κ)).toReal < ε at hSmall
  change compactGP (closedBallSpace (X n).toPointedMeasured r) (closedBallSpace (Y n).toPointedMeasured r) ≤
    2*δ + ((Y n).measure (radialShell (Y n).root r δ)).toReal at h₁
  change compactGP (closedBallSpace (Y n).toPointedMeasured r) (closedBallSpace Z.toPointedMeasured r) ≤
    2*δ + (Z.measure (radialShell Z.root r δ)).toReal at h₂
  linarith only [h₁,h₂,h₃,h₄,hTri,hSmall,he]

end WP.V5.MeasuredGeometry.CompactBallRestriction
