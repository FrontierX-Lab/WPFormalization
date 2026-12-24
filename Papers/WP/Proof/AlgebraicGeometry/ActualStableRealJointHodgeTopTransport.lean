import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeAssembly
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeRelabelTrace

/-! The full trace transforms by the real derivative of every actual chart change. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge.Character.Atlas.FramedCover

open StableReal ComplexEtale

local notation "st" => Newton.stable
local notation "d" => WP.dimension 4 0
local notation "P" => Joint.domains st
local notation "Idx" => Index (families st)

variable (U : FramedCover) (i : Idx) (z : (P i).coordinates.domain)

open Realization

variable (e : Pieces.Arrow (Joint.comparisons st)) {v : Model d} (h : v ∈ e.branch.change.source)

local notation "x" => source e h
local notation "y" => target e h
set_option maxRecDepth 4096

variable (b : Fin 10 → U.Sheets e.j (target e h))

theorem sheetForm_pull :
    U.sheetForm e.i x (U.relabel e h ∘ b) =
      exteriorPower.map 9 (pre (fderiv ℂ (⇑e.branch.change) v)) (U.sheetForm e.j y b) := by
  apply Subtype.ext
  rw [sheetForm_val,exteriorPower.coe_map,sheetForm_val]
  change _ = restrict (fderiv ℂ (⇑e.branch.change) v) _
  exact U.relabel_cochain e h (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7) (b 8) (b 9)

theorem dweights_pull :
    U.dweights e.i x (U.relabel e h ∘ b) =
      fun j => (U.dweights e.j y b j).comp ((fderiv ℂ (⇑e.branch.change) v).restrictScalars ℝ) := by
  funext j
  change fderiv ℝ (U.weight e.i x (U.relabel e h (b j.succ))) v = _
  rw [(U.relabel_weight e h (b j.succ)).fderiv_eq]
  have hw := (U.weight_smooth e.j y (b j.succ)).differentiableAt (by simp)
  exact (hw.hasFDerivAt.comp v
    ((change_analytic e h).differentiableAt.hasFDerivAt.restrictScalars ℝ)).fderiv

theorem pieceTop_pull (c : ℂ) :
    U.pieceTop e.i x c (U.relabel e h ∘ b) =
      (U.pieceTop e.j y c b).compContinuousLinearMap
        ((fderiv ℂ (⇑e.branch.change) v).restrictScalars ℝ) := by
  have hw : U.weight e.i x ((U.relabel e h ∘ b) 0) (source e h).val =
      U.weight e.j y (b 0) (target e h).val := (U.relabel_weight e h (b 0)).eq_of_nhds
  rw [pieceTop,pieceTop,hw,sheetForm_pull,dweights_pull,realTop_pull]
  rfl

theorem sumTop_pull (c : ℂ) :
    U.sumTop e.i x c =
      (U.sumTop e.j y c).compContinuousLinearMap
        ((fderiv ℂ (⇑e.branch.change) v).restrictScalars ℝ) := by
  let _ := U.sheetsFintype e.i x
  let _ := U.sheetsFintype e.j y
  let σ : (Fin 10 → U.Sheets e.j y) ≃ (Fin 10 → U.Sheets e.i x) :=
    Equiv.piCongrRight fun _ => U.relabel e h
  unfold sumTop
  dsimp only
  rw [← σ.sum_comp (U.pieceTop e.i x c)]
  apply ContinuousAlternatingMap.ext
  intro w
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact congrArg (fun F : Model d [⋀^Fin 18]→L[ℝ] ℝ => F w) (U.pieceTop_pull e h a c)

end WP.AlgebraicGeometry.MarkedCurves.Hodge.Character.Atlas.FramedCover
