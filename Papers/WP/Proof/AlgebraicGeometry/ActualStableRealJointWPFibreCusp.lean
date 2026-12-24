import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreArea

/-! The density extends in the complete cusp convention at every filled end. -/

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

theorem cusp_area (h : Immerses Γ f z) (ho : f z ∉ range (oldPoint Γ)) :
    CompleteCusp (areaLog f) z := by
  have hx : ¬ ∃ r, ReadsArea f z r := by
    rintro ⟨r, a, _, ha⟩
    obtain ⟨u, _, hu⟩ := ha.self_of_nhds.2
    exact ho ⟨_, hu.symm⟩
  refine ⟨by rw [areaLog, dite_eq_right hx], ?_⟩
  rcases he : f z with q | c
  · exact (ho ⟨q, he.symm⟩).elim
  obtain ⟨Q, hQ, hd⟩ := centre_logarithms Γ h c he
  refine ⟨Q, hQ, ?_⟩
  have ht := hQ.1.continuousAt.tendsto.norm
  rw [hQ.2.1, norm_zero] at ht
  have hh : ∀ᶠ w in 𝓝[≠] z, AnalyticAt ℂ Q w ∧ deriv Q w ≠ 0 ∧ ‖Q w‖ < 1 :=
    (hQ.1.eventually_analyticAt.and ((hQ.1.deriv.continuousAt.eventually_ne hQ.2.2).and
      (ht.eventually (Iio_mem_nhds zero_lt_one)))).filter_mono nhdsWithin_le_nhds
  have hd' := (eventually_nhdsWithin_iff.mp hd).eventually_nhds
  filter_upwards [hh, hQ.ne_zero, hd'.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with w hw hw' h₁ h₂
  obtain ⟨a, ha, hb⟩ := q_branch_frame (cuspClassFrame Γ c)
    (abs_pos.mpr (cuspClassShift_ne_zero Γ c)) hw.1 hw' hw.2.2 hw.2.1
  apply ReadsArea.eq
  refine ⟨a, ha, ?_⟩
  filter_upwards [hb, h₁, isOpen_compl_singleton.eventually_mem h₂] with v hv hc hu
  obtain ⟨hd, _, u, hq, heq⟩ := hv
  exact ⟨hd, _, heq.symm, (hc hu).2 u hq⟩

end Filling
end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
