import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinRotation

/-! A uniform linear bound for the actual vertical comparison in a smooth collision chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric Set Function
open scoped Topology ContDiff Manifold UpperHalfPlane

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.Geometry.Prestable ComplexEtale Forget Forget.Fibre Pieces
open Collision (stable_succ)
open Surface Realizable Physical.Holonomy.Goldman.Periods.Filling
open Surface.Sphere.Monodromy.DiskTurn

namespace Drop

local notation "k₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)
local notation "h₁" => stable_succ hr
local notation "F" => forget hr
local notation "Q" => source hr
local notation "P" => domains hr
local notation "V" => Model (WP.dimension g (n + 1))
local notation "R₀" => complexify (WP.dimension g (n + 1))

variable (i : Index (families (stable_succ hr))) {x : Model (WP.dimension g (n + 1))}
local notation "m₀" => Projection.onChart (F) i
local notation "idx" => Projection.onIndex (F) i
local notation "A" => Pieces.curve (P) (idx)
local notation "U₀" => LocalChart.domain (FramedChart.coordinates (Q i))

local notation "W" => RealModel (WP.dimension g (n + 1))
local notation "S₀" => arrows hr
local notation "Y₀" => realDiagram S₀
open WP.Geometry.Cohomology OpenSmoothChartArrows WP.External.TopPairing

theorem rotation_size (t : Fin n) (Y : V → V) {b : W} (hy : ContinuousAt Y ((R₀) b)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ y in 𝓝 b,
      ‖realRotation hr i t Y y‖ ≤ B * ‖(sectionAt hr t).coord i y‖ := by
  let L := (R₀).symm.toContinuousLinearMap
  let r := ‖Y ((R₀) b)‖ + 1
  let c := 2 * (Real.pi : ℂ) * Complex.I
  have hc : ContinuousAt (Y ∘ ⇑(R₀)) b := hy.comp (R₀).continuous.continuousAt
  have hp : 0 < r := by unfold r; positivity
  refine ⟨‖L‖ * ‖c‖ * r,by positivity,?_⟩
  filter_upwards [hc.norm.eventually (gt_mem_nhds (show ‖(Y ∘ ⇑(R₀)) b‖ < r by
    unfold r; simp))] with y h
  refine (L.le_opNorm (spinVector hr i t Y ((R₀) y))).trans ?_
  rw [spinVector,norm_smul,spinRate,norm_mul]
  change ‖L‖ * (‖(sectionAt hr t).coord i y‖ * ‖c‖ * ‖(Y ∘ ⇑(R₀)) y‖) ≤ _
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h.le (by positivity)) (norm_nonneg L)).trans_eq (by ring)

variable {hr} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)

include K in
theorem rotation_uniform {b : W} (hb : b ∈ (Y₀).chart i)
    (hz : (sectionAt hr t).coord i b = 0) (ε : ℝ)
    (hs : Smooth (A (m₀ ((R₀) b))).prestable.projection) :
    ∃ (Y : V → V) (C : ℝ), AnalyticAt ℂ Y ((R₀) b) ∧ 0 ≤ C ∧
    ∀ᶠ y in 𝓝 b,
      let v := realRotation hr i t Y y
      let z := (sectionAt hr t).coord i y
      fderiv ℝ ((F).chartMap i) y v = 0 ∧ fderiv ℝ ((sectionAt hr t).coord i) y v = spinRate z ∧
      ‖v‖ ≤ C * ‖z‖ ∧ (z ≠ 0 → ‖collisionAngular hr t ε i y ![v] - 1‖ ≤ C * ‖z‖) := by
  have hz' : (sectionAt hr t).coord i ((R₀).symm ((R₀) b)) = 0 := by simpa using hz
  obtain ⟨Y,hY,h⟩ := spin_frame hr i (x := (R₀) b) hb t hz' hs
  obtain ⟨B,hB,hb'⟩ := rotation_size hr i t Y hY.continuousAt
  let D := ‖K.orbitConnection ε i b‖ + 1
  have hd : 0 < D := by unfold D; positivity
  have hc := (K.orbitConnection_smooth ε i).continuousOn.continuousAt
    (((Y₀).chartOpen i).mem_nhds hb)
  refine ⟨Y,max B (D * B),hY,le_max_of_le_left hB,?_⟩
  filter_upwards [hb',(R₀).continuous.continuousAt.eventually h,
    ((Y₀).chartOpen i).eventually_mem hb,
    hc.norm.eventually (gt_mem_nhds (show ‖K.orbitConnection ε i b‖ < D by unfold D; simp))]
    with y hv hp hy hD
  intro v z
  obtain ⟨hF,hr'⟩ := rotation_deriv hr i t (b := y) hy hp.1 hp.2.1
  refine ⟨hF,hr',hv.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),?_⟩
  intro hn
  rw [rotation_angle hr i t hy hn v hr' ε,← K.orbitConnection_apply,norm_neg]
  exact ((K.orbitConnection ε i y).le_opNorm v).trans
    ((mul_le_mul hD.le hv (norm_nonneg _) hd.le).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
