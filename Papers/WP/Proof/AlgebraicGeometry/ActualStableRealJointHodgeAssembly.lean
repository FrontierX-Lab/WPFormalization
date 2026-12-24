import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeNodalPull
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeSheetTrace
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeWeightTop

/-! The real degree-eighteen trace on a stable genus-four chart, summed over all sheets. -/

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

def sheetForm (a : Fin 10 → U.Sheets i z) : ⋀[ℂ]^9 (Model d →L[ℂ] ℂ) :=
  ninth (U.step i z (a 0) (a 1)) (U.step i z (a 1) (a 2)) (U.step i z (a 2) (a 3))
    (U.step i z (a 3) (a 4)) (U.step i z (a 4) (a 5)) (U.step i z (a 5) (a 6))
    (U.step i z (a 6) (a 7)) (U.step i z (a 7) (a 8)) (U.step i z (a 8) (a 9))

theorem sheetForm_val (a : Fin 10 → U.Sheets i z) :
    (U.sheetForm i z a).val =
      U.cochain i z (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) := rfl

def dweights (a : Fin 10 → U.Sheets i z) (j : Fin 9) : Model d →L[ℝ] ℝ :=
  fderiv ℝ (U.weight i z (a j.succ)) z.val

def pieceTop (c : ℂ) (a : Fin 10 → U.Sheets i z) : Model d [⋀^Fin 18]→L[ℝ] ℝ :=
  U.weight i z (a 0) z.val • realTop c (U.dweights i z a) (U.sheetForm i z a)

def sumTop (c : ℂ) : Model d [⋀^Fin 18]→L[ℝ] ℝ :=
  let _ := U.sheetsFintype i z
  ∑ a : Fin 10 → U.Sheets i z, U.pieceTop i z c a

theorem pieceTop_zero (c : ℂ) (a : Fin 10 → U.Sheets i z) (k : Fin 10)
    (h : U.weight i z (a k) =ᶠ[𝓝 z.val] fun _ => 0) :
    U.pieceTop i z c a = 0 := by
  cases k using Fin.cases with
  | zero => rw [pieceTop,h.eq_of_nhds,zero_smul]
  | succ j =>
    have hj : U.dweights i z a j = 0 := by
      rw [dweights,h.fderiv_eq,fderiv_const_apply]
    rw [pieceTop,← weightTop_apply,
      (weightTop c (U.sheetForm i z a)).map_coord_zero j hj,smul_zero]

end WP.AlgebraicGeometry.MarkedCurves.Hodge.Character.Atlas.FramedCover
