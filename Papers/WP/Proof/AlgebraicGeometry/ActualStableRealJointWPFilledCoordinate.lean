import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPOldParameter

/-! Biholomorphic germs in the true filled surface give regular cusp parameters. -/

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

open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex
open Function.Periodic
open scoped UpperHalfPlane Manifold

namespace Filling
variable (Γ : Subgroup SL₂) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

open IsManifold

def Immerses (f : ℂ → FilledPoint Γ) (z : ℂ) : Prop :=
  ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω f z ∧ ∃ g : FilledPoint Γ → ℂ,
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω g (f z) ∧ g ∘ f =ᶠ[𝓝 z] id

theorem coordinate {f : ℂ → FilledPoint Γ} {z : ℂ} (h : Immerses Γ f z)
    {q : FilledPoint Γ} (hq : f z ∈ (chartAt ℂ q).source) :
    AnalyticAt ℂ (chartAt ℂ q ∘ f) z ∧ deriv (chartAt ℂ q ∘ f) z ≠ 0 := by
  obtain ⟨hf, g, hg, he⟩ := h
  have hu := contMDiffAt_of_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω)
    (chart_mem_maximalAtlas q) hq
  have hv := contMDiffAt_symm_of_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω)
    (chart_mem_maximalAtlas q) ((chartAt ℂ q).map_source hq)
  have ha := (hu.comp z hf).contDiffAt.analyticAt
  have hb := (hg.comp_of_eq hv ((chartAt ℂ q).left_inv hq)).contDiffAt.analyticAt
  refine ⟨ha, fun hn => ?_⟩
  have hic : (g ∘ (chartAt ℂ q).symm) ∘ (chartAt ℂ q ∘ f) =ᶠ[𝓝 z] id := by
    filter_upwards [he, hf.continuousAt.eventually ((chartAt ℂ q).open_source.mem_nhds hq)]
      with w hw hw'
    simp only [Function.comp_apply, (chartAt ℂ q).left_inv hw']
    exact hw
  have hd := hic.deriv_eq
  rw [deriv_comp z hb.differentiableAt ha.differentiableAt, hn, mul_zero, deriv_id] at hd
  exact zero_ne_one hd

theorem centre_coordinate {f : ℂ → FilledPoint Γ} {z : ℂ} (h : Immerses Γ f z)
    (c : ParabolicCuspClass Γ) (he : f z = newPoint Γ c) :
    CuspCoordinate (chartAt ℂ (newPoint Γ c) ∘ f) z := by
  have hq : f z ∈ (chartAt ℂ (newPoint Γ c)).source :=
    he.symm ▸ mem_chart_source ℂ (f z)
  have ha := coordinate Γ h hq
  exact ⟨ha.1, by rw [Function.comp_apply, he, centre_zero], ha.2⟩

end Filling

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
