import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistShellShield

/-! Removal of the cusp cutoff in the first-order pairing with a locally L² field. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter Metric Set MeasureTheory
open scoped ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
namespace Physical.Liouville.Puncture

local notation "Δ" => mirror ((1, Complex.I) : ℂ × ℂ)

theorem shield_dz_limit {w : ℂ → ℝ} {f : ℂ → ℂ} (hw : FibreIntegral.Test w)
    (hf : ∀ z ∈ tsupport w, z ≠ 0 → SmoothAt f z)
    (hi : ∃ r > 0, IntegrableOn (fun z => ‖f z‖ ^ 2) (ball 0 r)) :
    Integrable (fun z => (dz Δ (asComplex w) z * f z).im) ∧
      Tendsto (fun j => ∫ z, (dz Δ (asComplex (shield w j)) z * f z).im)
        atTop (𝓝 (∫ z, (dz Δ (asComplex w) z * f z).im)) := by
  obtain ⟨N,H,hH,hb⟩ := shield_dz_majorant hw hf hi
  let F := fun j z => (dz Δ (asComplex (shield w (N + j))) z * f z).im
  let G := fun z => (dz Δ (asComplex w) z * f z).im
  have hm (j : ℕ) : AEStronglyMeasurable (F j) volume :=
    (shield_dz_continuous hw hf (N+j)).aestronglyMeasurable
  have hle (j : ℕ) : ∀ᵐ z, ‖F j z‖ ≤ H z := no_origin.mono (hb j)
  have hl : ∀ᵐ z, Tendsto (fun j => F j z) atTop (𝓝 (G z)) := by
    filter_upwards [no_origin] with z hz
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [shield_off (w := w) N hz] with j hj
    have he : asComplex (shield w (N+j)) =ᶠ[𝓝 z] asComplex w := hj.fun_comp Complex.ofReal
    exact congrArg (fun u => (u * f z).im) (dz_congr he Δ)
  refine ⟨⟨aestronglyMeasurable_of_tendsto_ae _ hm hl,
    hasFiniteIntegral_of_dominated_convergence hH.hasFiniteIntegral hle hl⟩,?_⟩
  apply (tendsto_add_atTop_iff_nat N).mp
  have h := tendsto_integral_of_dominated_convergence H hm hH hle hl
  simpa only [F,G,Nat.add_comm N] using h

end Physical.Liouville.Puncture
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
