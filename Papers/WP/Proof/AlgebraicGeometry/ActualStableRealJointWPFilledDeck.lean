import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFilledRigidity
import Papers.WP.Proof.Local.WeilPetersson.RawFricke.PeripheralBorel

/-! The lift intertwines the actual projective groups and preserves primitive parabolics. -/

noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology ContDiff MatrixGroups Matrix.Norms.Elementwise

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
open WP.V5.Local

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
open WP.Geometry.HyperbolicModel IsManifold


variable (Γ Δ : Subgroup SL₂) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
local notation "π₀" => OrbitSurface.projection Γ
local notation "π₁" => OrbitSurface.projection Δ

open WP.V5.Local.Representation (mk_smul)
open WP.V5.Local.BorderedSource WP.Geometry.HyperbolicModel.Axial

variable (A : SL₂) (B : Γ ≃* Δ)
    (hb : ∀ (b : Γ) (z : ℍ), A • (b • z) = B b • (A • z))
include hb
omit [DiscreteTopology Γ] [DiscreteTopology Δ] [IsCancelSMul Γ ℍ] [IsCancelSMul Δ ℍ]

theorem deck_conjugate (a : Γ) :
    (QuotientGroup.mk (B a).val : PSL2) =
      QuotientGroup.mk A * (QuotientGroup.mk a.val : PSL2) * (QuotientGroup.mk A : PSL2)⁻¹ := by
  apply WP.V5.Local.Joint.pslToIsometryHom_injective
  apply IsometryEquiv.ext
  intro z
  rw [WP.V5.Local.Joint.pslToIsometryHom_apply, WP.V5.Local.Joint.pslToIsometryHom_apply,
    mul_smul, mul_smul, ← QuotientGroup.mk_inv, mk_smul, mk_smul, mk_smul, mk_smul]
  have h := hb a (A⁻¹ • z)
  rw [smul_inv_smul] at h
  exact h.symm

theorem deck_primitive (a : Γ) (ha : a ∈ primitiveParabolics Γ) :
    B a ∈ primitiveParabolics Δ := by
  refine ⟨fun he => ha.1 (B.injective (he.trans B.map_one.symm)), ?_, ?_⟩
  · have he := congrArg originalAbsoluteTrace (deck_conjugate Γ Δ A B hb a)
    rw [originalAbsoluteTrace_project, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul,
      ← QuotientGroup.mk_mul, originalAbsoluteTrace_project, trace_conjugate] at he
    exact he.trans ha.2.1
  · intro b m hm he
    exact ha.2.2 (B.symm b) m hm (by rw [← map_pow, he, B.symm_apply_apply])

end Filling

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
