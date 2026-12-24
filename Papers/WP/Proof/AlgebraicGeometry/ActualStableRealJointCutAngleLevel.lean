import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngleBlend

/-! Interpolate the connection on the annulus while retaining horizontal level forms. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Metric Set ContinuousAlternatingMap
open scoped Topology ContDiff Convolution
open WP.Geometry.Cohomology WP.External
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak

open ComplexEtale Surface.Degree
variable {d k l : ℕ}
local notation "E" => RealModel d
local notation "W" => actualRealContinuousWedge


theorem level_flux (Q T : Alt d 2) (θ η : Alt d 1) (ζ : E →L[ℝ] ℝ) (m b : ℝ) :
    boundaryFlux (levelForm Q T θ ζ m 0) (levelForm Q T θ ζ m b) η ζ =
      flux (Q - m • T) (b • T) η ζ := by
  have hh : levelForm Q T θ ζ m b - levelForm Q T θ ζ m 0 = b • T := by
    unfold levelForm
    rw [zero_sub,neg_smul,sub_smul]
    abel
  rw [boundaryFlux,hh]
  cases d with
  | zero => rfl
  | succ j =>
    let Y := levelForm Q T θ ζ m 0
    let F := Q - m • T
    rw [flux_succ,flux_succ]
    suffices he : realModelOneWedge ζ (transgress Y (b • T) η j) =
        realModelOneWedge ζ (transgress F (b • T) η j) by rw [he]
    apply wedge_congr
    intro v hv
    obtain ⟨L,hL,hl⟩ := to_kernel ζ
    have he : L ∘ v = v := funext fun i => hl _ (hv i)
    have e : Y.compContinuousLinearMap L = F.compContinuousLinearMap L := by
      have hy : Y = levelForm F T θ ζ m m := by
        unfold Y F levelForm
        rw [sub_self,zero_smul,zero_sub,neg_smul]
        abel
      rw [hy,level_pull _ _ _ _ _ L hL]
    have hp : (transgress Y (b • T) η j).compContinuousLinearMap L =
        (transgress F (b • T) η j).compContinuousLinearMap L := by
      rw [← transgress_pullback,← transgress_pullback,e]
    have hj : transgress Y (b • T) η j (L ∘ v) =
        transgress F (b • T) η j (L ∘ v) :=
      congrArg (fun a : Alt (j + 1) (2 * j + 1) => a v) hp
    rwa [he] at hj

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
