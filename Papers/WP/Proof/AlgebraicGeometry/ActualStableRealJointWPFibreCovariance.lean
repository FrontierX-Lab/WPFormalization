import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreCusp

/-! Analytic changes of filling and changes of coordinate preserve the hyperbolic area form. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter Set
open scoped Topology ContDiff MatrixGroups Matrix.Norms.Elementwise UpperHalfPlane Manifold

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
open WP.V5.Local WP.V5.Local.Representation
namespace Physical.Holonomy.Goldman.Periods

open Physical.Liouville
local notation "SL₂" => SL(2, ℝ)

open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.FilledWeightCocycle
open Function.Periodic
namespace Filling

variable {Γ Δ : Subgroup SL₂} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
local notation "π₀" => WP.Geometry.HyperbolicModel.OrbitSurface.projection Γ
local notation "π₁" => WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ

variable {f : ℂ → FilledPoint Γ} {z : ℂ} {r s : ℝ}

theorem area_change {g : ℂ → FilledPoint Δ} {t : ℂ → ℂ}
    (e : FilledPoint Δ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ FilledPoint Γ)
    (hc : ∀ p, e (oldPoint Δ p) ∈ range (oldPoint Γ))
    (hc' : ∀ p, e.symm (oldPoint Γ p) ∈ range (oldPoint Δ))
    (hg : Immerses Δ g (t z)) (ho : g (t z) ∈ range (oldPoint Δ))
    (ht : AnalyticAt ℂ t z) (hn : deriv t z ≠ 0)
    (he : f =ᶠ[𝓝 z] e ∘ g ∘ t) :
    Real.exp (areaLog f z) = Real.exp (areaLog g (t z)) * Complex.normSq (deriv t z) := by
  obtain ⟨A, _, hA, _⟩ := filled_rigidity Δ Γ e hc hc'
  obtain ⟨b, hb⟩ := regular_area hg ho
  let r := Real.exp (areaLog g (t z)) * Complex.normSq (deriv t z)
  have hr : 0 < r := mul_pos (Real.exp_pos _) (Complex.normSq_pos.mpr hn)
  have hp := hb.self_of_nhds.2.2.1
  have h : PullMetric (Real.log r) (b ∘ t) z := by
    refine ⟨hp.1, hp.2.1.comp _ ht.differentiableAt, ?_⟩
    rw [Real.exp_log hr, deriv_comp z hp.2.1 ht.differentiableAt, Complex.normSq_mul,
      ← hp.2.2, Function.comp_apply]
    unfold r
    ring
  have hs : ReadsArea f z (Real.log r) := by
    refine ⟨_, mobius_pull A h, ?_⟩
    filter_upwards [ht.eventually_analyticAt, ht.continuousAt.eventually hb, he]
      with w hw hv hw'
    obtain ⟨ha, _, hp', _, u, hu, hu'⟩ := hv
    refine ⟨(mobius_derivative A hp'.1).1.comp w (ha.differentiableAt.comp w
      hw.differentiableAt), A • u, ?_, ?_⟩
    · rw [Function.comp_apply, Function.comp_apply, ← hu, mobiusComplex,
        UpperHalfPlane.ofComplex_apply]
    rw [hw', Function.comp_apply, Function.comp_apply, hu', hA]
  rw [hs.eq, Real.exp_log hr]

end Filling
end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
