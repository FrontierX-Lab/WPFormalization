import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFilledCoordinate

/-! The punctured germ of a filled conformal chart reads every logarithm of its coordinate. -/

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

theorem centre_logarithms {f : ℂ → FilledPoint Γ} {z : ℂ} (h : Immerses Γ f z)
    (c : ParabolicCuspClass Γ) (he : f z = newPoint Γ c) :
    ∃ Q, CuspCoordinate Q z ∧ ∀ᶠ w in 𝓝[≠] z, f w ∈ Set.range (oldPoint Γ) ∧
      ∀ v : ℍ, qParam |cuspClassShift Γ c| v = Q w →
        f w = oldPoint Γ (WP.Geometry.HyperbolicModel.OrbitSurface.projection Γ
          (cuspClassFrame Γ c • v)) := by
  let q := chartAt ℂ (newPoint Γ c)
  let Q : ℂ → ℂ := q ∘ f
  have hQ : CuspCoordinate Q z := centre_coordinate Γ h c he
  refine ⟨Q, hQ, ?_⟩
  have hs : f z ∈ q.source := by rw [he]; exact mem_chart_source _ _
  filter_upwards [hQ.ne_zero,
    (h.1.continuousAt.eventually (q.open_source.mem_nhds hs)).filter_mono nhdsWithin_le_nhds]
    with w hw hs'
  have ht : Q w ∈ (centerFilledChart Γ c).target := q.map_source hs'
  rw [centerFilledChart_target] at ht
  have ht' : ‖Q w‖ < fillRadius := ht
  have ho : q.symm (Q w) = f w := q.left_inv hs'
  refine ⟨?_, fun v hv => ho.symm.trans (centre_parameter Γ c _ ht' v hv)⟩
  let v : PuncturedDisk fillRadius := ⟨Q w, hw, ht'⟩
  refine ⟨classDiskMap Γ fillCut fillCut_pos c v, ?_⟩
  apply Eq.trans _ ho
  change _ = (centerFilledChart Γ c).symm (Q w)
  rw [centerFilledChart_symm_apply Γ c (Q w) ht']
  exact (centerChart_puncture Γ c v).symm

end Filling

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
