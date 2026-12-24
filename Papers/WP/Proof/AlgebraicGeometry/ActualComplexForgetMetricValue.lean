import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMetricChern
/-! Evaluate the curvature of the real marked connection on a real parameter domain. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Fibre

open Tail SepTree.Cutting

open Metric

variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    {F : Projection (stableSystem hr) Q P} {C : StableMarkedCurveFamily k g n}


open Moving Moving.FibreIntegral Moving.FibreIntegral.Relative

variable [∀ i, LocallyOfFiniteType (Z i).ground]
    {l : Fin (n + 1)} {B : Q.Pairs} (m : Hermitian.Metric (line B l))

theorem eval_chern {i : Index Z} {t : RealModel e} (ht : t ∈ (realDiagram B).chart i)
    (u v : RealModel e) :
    (chern B l m).curvature.val i t ![u,v] =
      hessian (Hermitian.J e) (logMetric m i) (complexify e u) (complexify e v)
        (complexify e t) := by
  rw [real_chern,(changeMap B).pullbackForm_apply _ i ht,
      OpenComplexLineConnection.curvature_apply _ _ ((changeMap B).mapsChart _ ht)]
  change ((realLineChernForm (Hermitian.form (m.normSq i)) (complexify e t)).compContinuousLinearMap
    (fderiv ℝ (complexify e) t)) ![u,v] = _
  have hi : complexify e t ∈ (Q i).coordinates.domain := ht
  rw [log_chern m hi, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    (complexify e).hasFDerivAt.fderiv]
  rw [show (complexify e).toContinuousLinearMap ∘ ![u,v] =
      ![complexify e u,complexify e v] by funext k';fin_cases k' <;> rfl]
  exact dc_two _ (log_smooth m hi) _ _
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
