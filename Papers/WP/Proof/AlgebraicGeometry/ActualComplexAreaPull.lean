import Papers.WP.Proof.AlgebraicGeometry.ActualComplexAreaDetection
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskParametrization

/-! Each regular point of each fibre disk admits a global two-form with
nonzero pullback there in the positively oriented real basis. -/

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

namespace System

variable (S : System F C) (i : Fin S.size)

open Pieces.Moving.FibreIntegral.Plane

variable [Smooth C.prestable.projection] (R : Q.Pairs)

theorem param_tangent {z : ℂ} (hz : z ∈ ball (0 : ℂ) (S.disk i).r) :
    fderiv ℝ ((S.charts R).param i) z ∘ ![1,Complex.I] =
      ![(complexify e).symm (deriv (S.patch i).a z),
        (complexify e).symm (Complex.I • deriv (S.patch i).a z)] := by
  let f := (S.patch i).a
  have h := ((S.patch i).analytic z (ball_subset_closedBall hz)).differentiableAt
  have D := (complexify e).symm.hasFDerivAt.comp z (h.hasFDerivAt.restrictScalars ℝ)
  change fderiv ℝ ((complexify e).symm ∘ (S.patch i).a) z ∘ ![1,Complex.I] = _
  rw [D.fderiv]
  funext j
  fin_cases j
  · change (complexify e).symm (fderiv ℂ f z 1) = (complexify e).symm (deriv f z)
    rw [fderiv_apply_one_eq_deriv]
  · change (complexify e).symm (fderiv ℂ f z Complex.I) =
      (complexify e).symm (Complex.I • deriv f z)
    rw [fderiv_eq_smul_deriv]

theorem detecting_pull {z : ℂ} (hz : z ∈ ball (0 : ℂ) (S.disk i).r) :
    ∃ β : (realDiagram R).forms 2, (S.charts R).pull β i z ![1,Complex.I] ≠ 0 := by
  obtain ⟨β, hβ⟩ := detecting_form R ((S.patch i).lands z) ((S.patch i).regular hz)
  refine ⟨β, ?_⟩
  change β.val (S.patch i).i ((complexify e).symm ((S.patch i).a z))
    (fderiv ℝ ((S.charts R).param i) z ∘ ![1,Complex.I]) ≠ 0
  rw [S.param_tangent i R hz]
  exact hβ

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
