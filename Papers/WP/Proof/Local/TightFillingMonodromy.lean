import Papers.WP.Proof.Local.TightFillingInduction
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.FilledCuspDeckTransport
import Papers.WP.Proof.Local.ConformalWitness.CuspDiskFamily.FilledParabolicMonodromy

/-! Moving the base point along the lifted path preserves the actual deck element. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut.TightFill
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.BorderedSource
open WP.External.ShortLoopStraighteningGeometry

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

local notation "π₀" => OrbitSurface.projection Γ
local notation "T₀" => Loops.projection_isQuotientCoveringMap Γ

theorem moved {x y : OrbitSurface Γ} (p : Path y x) (a : FundamentalGroup (OrbitSurface Γ) y)
    (e : π₀ ⁻¹' {x}) :
    Loops.fiberFundamentalGroupEquiv Γ e (shift p a) =
      Loops.fiberFundamentalGroupEquiv Γ
        ((T₀).isCoveringMap.monodromy (Path.Homotopic.Quotient.mk p).symm e) a := by
  let C := (T₀).isCoveringMap
  let q := Path.Homotopic.Quotient.mk p
  let z := C.monodromy q.symm e
  let d := (Loops.fiberFundamentalGroupEquiv Γ z a).unop
  have hz : C.monodromy a z = (T₀).toPermFiber _ d z :=
    Subtype.ext (T₀).unop_fundamentalGroupToMulOpposite_smul.symm
  apply MulOpposite.unop_injective
  apply IsCancelSMul.right_cancel _ _ e.val
  refine (T₀).unop_fundamentalGroupToMulOpposite_smul.trans ?_
  change (C.monodromy (q.symm.trans (a.toPath.trans q)) e).val = d • e.val
  rw [C.monodromy_trans_apply, C.monodromy_trans_apply, hz, (T₀).monodromy_toPermFiber]
  change d • (C.monodromy q (C.monodromy q.symm e)).val = _
  rw [← C.monodromy_trans_apply, Path.Homotopic.Quotient.symm_trans, C.monodromy_refl]
  rfl

theorem local_power {x : OrbitSurface Γ} (e : π₀ ⁻¹' {x}) (a : Path x x)
    (b : primitiveParabolics Γ)
    (ha : ∀ t, oldPoint Γ (a t) ∈ range (centerChart Γ (Quotient.mk _ b))) :
    ∃ (k : Γ) (n : ℤ), (Loops.fiberFundamentalGroupEquiv Γ e
      (Path.Homotopic.Quotient.mk a)).unop = k * b.val ^ n * k⁻¹ := by
  let h := a.source.trans e.property.symm
  let F := (T₀).isCoveringMap.liftPath a e.val h
  let f : ClosedLoop (OrbitSurface Γ) := ⟨a.toContinuousMap, a.source.trans a.target.symm⟩
  refine deck_conjugate_power_in_center_chart Γ b f F
    ((T₀).isCoveringMap.liftPath_lifts ..) _ ?_ ha
  rw [show F 0 = e.val from (T₀).isCoveringMap.liftPath_zero ..]
  exact ((T₀).unop_fundamentalGroupToMulOpposite_smul (e := e)
    (γ := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk a))).symm

end WP.V5.GenuineChildCut.TightFill
