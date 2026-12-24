import Papers.WP.Proof.AlgebraicGeometry.ActualComplexSectionDiskGauge

/-! Evaluate the localized curvature on a transverse fibre disk. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision.Weight

open WP.External.TopPairing MeasureTheory Metric Set Pieces.Moving.Radial

variable {I A : Type} {d : ℕ} {C : OpenSmoothChartArrows I A (RealModel d)}
    {L : OpenComplexLineFrames C}
    (w : Weight L) (s : OpenLineSection L) (D : OpenComplexLineConnection C L)
    {ε : ℝ} (he : 0 < ε)

variable {i : I} {U : Set ℂ} {p : ℂ → RealModel d} {u : ℂ → ℂ}

def readDisk (i : I) (p : ℂ → RealModel d) (z : ℂ) : ℝ :=
  D.curvature.val i (p z) ![fderiv ℝ p z 1, fderiv ℝ p z Complex.I]

theorem on_disk {R : ℝ} (hR : 0 < R) (ho : IsOpen U) (hb : closedBall 0 R ⊆ U)
    (hp : ContDiffOn ℝ ∞ p U) (hi : MapsTo p U (C.chart i))
    (hu : ContDiffOn ℝ ∞ u U) (hn : ∀ z ∈ U, u z ≠ 0)
    (ha : ∀ z ∈ U, R < ‖z‖ →
      (D.localForm i (p z)).compContinuousLinearMap (fderiv ℝ p z) +
        complexLineGaugeForm u z = complexLineGaugeForm (fun w : ℂ => w⁻¹) z) :
    IntegrableOn (readDisk D i p) U ∧ (∫ z in U, readDisk D i p z) = 1 := by
  let B (z : ℂ) := (D.localForm i (p z)).compContinuousLinearMap (fderiv ℝ p z) +
    complexLineGaugeForm u z
  have hB : ContDiffOn ℝ ∞ B U := by
    have hdf : ContDiffOn ℝ ∞ (fderiv ℝ p) U := by
      intro z hz
      exact ((hp.contDiffAt (ho.mem_nhds hz)).fderiv_right (by simp)).contDiffWithinAt
    have hm : ContDiffOn ℝ ∞ (D.localForm i ∘ p) U := (D.smooth i).comp hp hi
    exact (contDiffOn_alternating_pullback _ _ hm hdf).add (fun z hz =>
      (contDiffAt_complexLineGaugeForm (hu.contDiffAt (ho.mem_nhds hz)) (hn z hz)).contDiffWithinAt)
  have hc : EqOn (readDisk D i p) (fun z => realLineChernForm B z ![1,Complex.I]) U := by
    intro z hz
    have h₁ := ((D.smooth i).contDiffAt ((C.chartOpen i).mem_nhds (hi hz)))
    have h₂ := ho.mem_nhds hz
    have he := realLineChernForm_overlap p u (D.localForm i) B (x := z)
      ((hp.contDiffAt h₂).of_le (by simp)) ((hu.contDiffAt h₂).of_le (by simp)) (hn z hz)
      (h₁.differentiableAt (by simp)) ((hB.contDiffAt h₂).differentiableAt (by simp))
      EventuallyEq.rfl
    change readDisk D i p z = realLineChernForm B z ![1,Complex.I]
    rw [he,readDisk,D.curvature_apply i (hi hz)]
    apply congrArg (realLineChernForm (D.localForm i) (p z))
    funext j
    fin_cases j <;> rfl
  obtain ⟨hi',he⟩ := open_integral hR ho hb hB ha
  exact ⟨hi'.congr_fun hc.symm ho.measurableSet,
    (setIntegral_congr_fun ho.measurableSet hc).trans he⟩

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision.Weight
