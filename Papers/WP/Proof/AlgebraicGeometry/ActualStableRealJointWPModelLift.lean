import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanFlowLift

/-! The upper half-plane matrix frame is a smooth special-linear frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter
open scoped Topology ContDiff MatrixGroups Matrix.Norms.Elementwise

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
open WP.V5.Local WP.V5.Local.Representation

namespace Physical.Holonomy.Goldman.Periods

open Physical.Liouville
local notation "SL₂" => SL(2, ℝ)

theorem model_det (x s θ : ℝ) (hs : s ≠ 0) : (model x s θ).det = 1 := by
  rw [model, Matrix.det_mul]
  have ht : (turn θ).det = 1 := by
    rw [Matrix.det_fin_two]
    change Real.cos θ * Real.cos θ - -Real.sin θ * Real.sin θ = 1
    nlinarith [Real.sin_sq_add_cos_sq θ]
  rw [ht, mul_one]
  simp [triangular, Matrix.det_fin_two, hs]

def halfFrame (z : ℂ) (θ : ℝ) : SL₂ :=
  if h : 0 < z.im then
    ⟨model z.re (Real.sqrt z.im) θ, model_det _ _ _ (Real.sqrt_pos.mpr h).ne'⟩
  else 1

theorem halfFrame_matrix {z : ℂ} (θ : ℝ) (h : 0 < z.im) :
    (halfFrame z θ).val = model z.re (Real.sqrt z.im) θ := by
  simp only [halfFrame, dite_eq_left h]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E}

theorem model_smooth {x s θ : E → ℝ} (hx : ContDiffAt ℝ ∞ x p)
    (hs : ContDiffAt ℝ ∞ s p) (hθ : ContDiffAt ℝ ∞ θ p) (hn : s p ≠ 0) :
    ContDiffAt ℝ ∞ (fun q => model (x q) (s q) (θ q)) p := by
  have h₁ : ContDiffAt ℝ ∞ (fun q => triangular (x q) (s q)) p :=
    four.contDiff.contDiffAt.comp p
      (hs.prodMk ((hx.neg.div hs hn).prodMk (contDiffAt_const.prodMk (hs.inv hn))))
  have h₂ : ContDiffAt ℝ ∞ (fun q => turn (θ q)) p :=
    four.contDiff.contDiffAt.comp p
      (hθ.cos.prodMk (hθ.sin.neg.prodMk (hθ.sin.prodMk hθ.cos)))
  exact (matrixProduct.contDiff.contDiffAt.comp p h₁).clm_apply h₂

theorem halfFrame_smooth {z : E → ℂ} {θ : E → ℝ} (hz : ContDiffAt ℝ ∞ z p)
    (hθ : ContDiffAt ℝ ∞ θ p) (h : 0 < (z p).im) :
    ContDiffAt ℝ ∞ (fun q => (halfFrame (z q) (θ q)).val) p := by
  have hi := Complex.imCLM.contDiff.contDiffAt.comp p hz
  have hr := Complex.reCLM.contDiff.contDiffAt.comp p hz
  refine (model_smooth hr (hi.sqrt h.ne') hθ (Real.sqrt_pos.mpr h).ne').congr_of_eventuallyEq ?_
  filter_upwards [hi.continuousAt.eventually (Ioi_mem_nhds h)] with q hq
  exact halfFrame_matrix _ hq

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
