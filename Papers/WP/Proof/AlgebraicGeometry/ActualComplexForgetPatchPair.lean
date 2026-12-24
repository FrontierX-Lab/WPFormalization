import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetRankSmooth
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetProductCoordinate
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFibrePatch

/-! Differentials of the two parameters on a closed fibre disk. -/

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

namespace Patch

variable (D : Patch F C)

def pair (y : Model e) : Model d × ℂ := (F.onChart D.i y,D.b y)

theorem pair_at {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) D.disk.r) :
    D.pair (D.a z) = (D.x,z) := Prod.ext (D.projects _ hz) (D.inverse _ hz)

theorem pair_analytic {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) D.disk.r) :
    AnalyticAt ℂ D.pair (D.a z) :=
  (F.analytic _ _ (D.lands z)).prod (D.read _ hz)

theorem vertical_vector {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) D.disk.r) :
    fderiv ℂ (F.onChart D.i) (D.a z) (deriv D.a z) = 0 ∧
    fderiv ℂ D.b (D.a z) (deriv D.a z) = 1 := by
  have hu : UniqueDiffWithinAt ℂ (closedBall (0 : ℂ) D.disk.r) z := by
    have hi : (interior (closedBall (0 : ℂ) D.disk.r)).Nonempty :=
      ⟨0,mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ D.disk.pos)⟩
    exact (uniqueDiffOn_convex (convex_closedBall _ _) hi _ hz).mono_field
  have ha := (D.analytic _ hz).differentiableAt.hasFDerivAt
  have hf := (F.analytic _ _ (D.lands z)).differentiableAt.hasFDerivAt
  have hb := (D.read _ hz).differentiableAt.hasFDerivAt
  have h₁ := hu.eq (hf.comp z ha).hasFDerivWithinAt
    ((hasFDerivAt_const (𝕜 := ℂ) D.x z).hasFDerivWithinAt.congr (fun t h => D.projects t h)
      (D.projects z hz))
  have h₂ := hu.eq (hb.comp z ha).hasFDerivWithinAt
    ((hasFDerivAt_id (𝕜 := ℂ) z).hasFDerivWithinAt.congr (fun t h => D.inverse t h)
      (D.inverse z hz))
  rw [← fderiv_apply_one_eq_deriv,← ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.comp_apply,h₁,h₂]
  exact ⟨rfl,rfl⟩
end Patch

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
