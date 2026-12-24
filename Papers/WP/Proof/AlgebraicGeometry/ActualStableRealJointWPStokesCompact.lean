import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPStokesCancellation

/-! A test function only needs the form to be smooth on its support. -/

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

variable {w : ℂ → ℝ} {b : Ω}

theorem product_rule (hw : Test w)
    (hb : ∀ z ∈ tsupport w, ContDiffAt ℝ ∞ b z) (v u z : ℂ) :
    dir v (w * (fun y => b y u)) z =
      dir v w z * b z u + w z * dir v (fun y => b y u) z := by
  by_cases hz : z ∈ tsupport w
  · have he : ContDiffAt ℝ ∞ (fun y => b y u) z :=
      (hb z hz).clm_apply contDiffAt_const
    have hf := (hw.smooth.differentiable (by simp) z).hasFDerivAt
    have hg := (he.differentiableAt (by simp)).hasFDerivAt
    simp [dir, (hf.mul hg).fderiv, mul_comm, add_comm]
  have h := notMem_tsupport_iff_eventuallyEq.mp hz
  have hh : w * (fun y => b y u) =ᶠ[𝓝 z] 0 := by
    filter_upwards [h] with t ht
    simp [ht]
  simp [dir, hh.fderiv_eq, h.fderiv_eq, h.self_of_nhds]

theorem compact (hw : Test w) (hb : ∀ z ∈ tsupport w, ContDiffAt ℝ ∞ b z)
    (hi : Integrable (fun z => w z * curl b z)) :
    (∫ z, w z * curl b z) = -∫ z, exterior w b z := by
  let F := fun u : ℂ => w * (fun y => b y u)
  have hf (u : ℂ) : ContDiff ℝ ∞ (F u) := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ tsupport w
    · exact hw.smooth.contDiffAt.mul ((hb z hz).clm_apply contDiffAt_const)
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with t ht
    simp [F, ht]
  have hc (u : ℂ) : HasCompactSupport (F u) :=
    hw.compact.mul_right (f' := fun y => b y u)
  obtain ⟨hi₁, he₁⟩ := Radial.partial_integral (hf Complex.I) (hc _) 1
  obtain ⟨hi₂, he₂⟩ := Radial.partial_integral (hf 1) (hc _) Complex.I
  have he : exterior w b =
      fun z => (fderiv ℝ (F Complex.I) z 1 - fderiv ℝ (F 1) z Complex.I) -
        w z * curl b z := by
    funext z
    change _ = (dir 1 (F Complex.I) z - dir Complex.I (F 1) z) - _
    unfold F
    rw [product_rule hw hb, product_rule hw hb]
    unfold curl exterior
    ring
  have h₁₂ : Integrable (fun z =>
      fderiv ℝ (F Complex.I) z 1 - fderiv ℝ (F 1) z Complex.I) := hi₁.sub hi₂
  rw [he, integral_sub h₁₂ hi, integral_sub hi₁ hi₂, he₁, he₂]
  ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.PuncturedStokes
