import Papers.WP.Proof.AlgebraicGeometry.ActualComplexSectionDiskCurvature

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


include he in
theorem nearZero_flat {x : RealModel d} (hl : ε / 2 < w.squared s i x) :
    (w.nearZero s D ε).localForm i x =
      complexLineGaugeForm (fun y => (s.coord i y)⁻¹) x := by
  have h : 1 < w.scaled s ε i x := by
    unfold scaled
    rw [div_mul_eq_mul_div,lt_sub_iff_add_lt,lt_div_iff₀ he]
    linarith
  have hh : (w.outside s ε).weight i x = 1 := Real.smoothTransition.one_of_one_le h.le
  simp only [nearZero,LineTrivializationCutoff.flatten,hh,sub_self,zero_smul,one_smul,zero_add]
  rfl

include he in
theorem simple_zero {R : ℝ} (hR : 0 < R) (ho : IsOpen U) (hb : closedBall 0 R ⊆ U)
    (hp : ContDiffOn ℝ ∞ p U) (hi : MapsTo p U (C.chart i))
    (hu : ContDiffOn ℝ ∞ u U) (hn : ∀ z ∈ U, u z ≠ 0)
    (h : ∀ z ∈ U, s.coord i (p z) = z * u z)
    (hl : ∀ z ∈ U, R < ‖z‖ → ε / 2 < w.squared s i (p z)) :
    IntegrableOn (readDisk (w.nearZero s D ε) i p) U ∧
      (∫ z in U, readDisk (w.nearZero s D ε) i p z) = 1 := by
  apply on_disk _ hR ho hb hp hi hu hn
  intro z hz h₀
  rw [w.nearZero_flat s D he (hl z hz h₀)]
  have hd (y) (hy : y ∈ U) : DifferentiableAt ℝ (s.coord i) (p y) :=
    ((s.smooth i).contDiffAt ((C.chartOpen i).mem_nhds (hi hy))).differentiableAt (by simp)
  exact disk_gauge ho hp hd hu hn h hz (norm_pos_iff.mp (hR.trans h₀))

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision.Weight
