import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeMaurer
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeSheetTrace

/-! Rewriting the actual trace on supported sheets as ordered differences of connection forms. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge.Character.Atlas.FramedCover

open StableReal ComplexEtale ExteriorAlgebra

local notation "st" => Newton.stable
local notation "d" => WP.dimension 4 0
local notation "P" => Joint.domains st
local notation "Idx" => Index (families st)

variable (U : FramedCover) (i : Idx) (z : (P i).coordinates.domain)


def maurer (a : U.Sheets i z) : Mat (Model d) := m (U.arrow i z a).gauge

theorem maurer_degree (a : U.Sheets i z) (p q : Fin 4) :
    U.maurer i z a p q ∈ ⋀[ℂ]^1 (Model d →L[ℂ] ℂ) :=
  m_degree (U.arrow i z a).gauge p q

theorem step_action (a b : U.Sheets i z) : ∀ᶠ t in 𝓝 z.val,
    (U.arrow i z a).gauge.frame t * (U.step i z a b).gauge.frame t =
      (U.arrow i z b).gauge.frame t := by
  filter_upwards [U.step_frame i z a b] with t ht
  rw [ht,mul_inv_cancel_left]

theorem cochain_maurer (a : Fin 10 → U.Sheets i z) :
    U.cochain i z (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) =
      (prod9 fun k => U.maurer i z (a k.succ) - U.maurer i z (a k.castSucc)).trace :=
  cup_maurer (fun j => (U.arrow i z (a j)).gauge)
    (fun k => (U.step i z (a k.castSucc) (a k.succ)).gauge)
    (fun k => U.step_action i z (a k.castSucc) (a k.succ))

end WP.AlgebraicGeometry.MarkedCurves.Hodge.Character.Atlas.FramedCover
