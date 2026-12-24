import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPStokesTransport

/-! The partition derivative terms vanish for singular forms at isolated markings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.PuncturedStokes

open ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral Plane
open Physical.Liouville.Puncture

local notation "Ω" => ℂ → ℂ →L[ℝ] ℝ

theorem exterior_constant {w : ℂ → ℝ} {z : ℂ} {c : ℝ} (h : w =ᶠ[𝓝 z] fun _ => c) (b : Ω) :
    exterior w b =ᶠ[𝓝 z] 0 := by
  filter_upwards [h.eventuallyEq_nhds] with y hy
  simp [exterior, dir, hy.fderiv_eq]

theorem exterior_cont {w : ℂ → ℝ} {b : Ω} {z : ℂ} (hw : ContDiff ℝ ∞ w)
    (h : ContDiffAt ℝ ∞ b z ∨ ∃ c, w =ᶠ[𝓝 z] fun _ => c) :
    ContinuousAt (exterior w b) z := by
  rcases h with h|⟨c,h⟩
  · have he (v : ℂ) : ContinuousAt (fun y => b y v) z :=
      (h.clm_apply contDiffAt_const).continuousAt
    exact ((smooth_dir hw 1).continuous.continuousAt.mul (he Complex.I)).sub
      ((smooth_dir hw Complex.I).continuous.continuousAt.mul (he 1))
  exact (continuousAt_const (y := (0 : ℝ))).congr (exterior_constant h b).symm

variable {ι : Type} [Fintype ι] (C : Cover ι) (a : ι → Ω)

variable (hs : ∀ i j z, z ∈ tsupport (C.weight i i) →
    ContDiffAt ℝ ∞ (a i) z ∨ ∃ c, C.weight i j =ᶠ[𝓝 z] fun _ => c)

include hs in
theorem parts_integrable (i j : ι) :
    Integrable (leftPart C a i j) ∧ Integrable (rightPart C a i j) := by
  have hl : Continuous (leftPart C a i j) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    apply (C.smooth i j).continuous.continuousAt.mul
    apply exterior_cont (C.smooth i i)
    by_cases hz : z ∈ tsupport (C.weight i i)
    · exact hs i i z hz
    exact Or.inr ⟨0, notMem_tsupport_iff_eventuallyEq.mp hz⟩
  have hr : Continuous (rightPart C a i j) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hz : z ∈ tsupport (C.weight i i)
    · exact (C.smooth i i).continuous.continuousAt.mul
        (exterior_cont (C.smooth i j) (hs i j z hz))
    apply (continuousAt_const (y := (0 : ℝ))).congr
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with y hy
    simp [rightPart, hy]
  exact ⟨hl.integrable_of_hasCompactSupport
    ((exterior_compact (C.compact i) (a i)).mul_left (f := C.weight i j)),
    hr.integrable_of_hasCompactSupport
      ((C.compact i).mul_right (f' := exterior (C.weight i j) (a i)))⟩

include hs in
theorem cancel (he : ∀ i j, ∀ᵐ z : ℂ, z ∈ (C.change i j).source →
    a i z = (a j (C.change i j z)).comp (fderiv ℝ (C.change i j) z)) :
    (∑ i, ∫ z, exterior (C.weight i i) (a i) z) = 0 := by
  calc
    _ = ∑ i, ∑ j, ∫ z, leftPart C a i j z := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← integral_finsetSum _ (fun j _ => (parts_integrable C a hs i j).1)]
      simp only [leftPart_sum]
    _ = ∑ i, ∑ j, ∫ z, rightPart C a i j z := by
      simp only [fun i j => transport_form C a i j (he i j)]
      rw [Finset.sum_comm]
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [← integral_finsetSum _ (fun j _ => (parts_integrable C a hs i j).2)]
      simp only [rightPart_sum, integral_zero]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.PuncturedStokes
