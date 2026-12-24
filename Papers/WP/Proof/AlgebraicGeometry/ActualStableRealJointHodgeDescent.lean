import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeTopTransport
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeFrozen

/-! Descent of the full weighted trace, with extension by zero outside each chart. -/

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

local notation "C" => Pieces.diagram (Joint.comparisons st)

open Classical in
def extended (c : ℂ) (v : Model d) : Model d [⋀^Fin 18]→L[ℝ] ℝ :=
  if hv : v ∈ (P i).coordinates.domain then U.sumTop i ⟨v,hv⟩ c else 0

theorem extended_in (c : ℂ) (v : Model d) (hv : v ∈ (P i).coordinates.domain) :
    U.extended i c v = U.sumTop i ⟨v,hv⟩ c := dite_eq_left hv

theorem extended_out (c : ℂ) (v : Model d) (hv : v ∉ (P i).coordinates.domain) :
    U.extended i c v = 0 := dite_eq_right hv

theorem extended_near (c : ℂ) :
    let _ := U.sheetsFintype i z
    U.extended i c =ᶠ[𝓝 z.val] fun y =>
      ∑ b : Fin 10 → U.Sheets i z, U.frozen i z c b y := by
  let _ := U.sheetsFintype i z
  dsimp only
  have he := (P i).coordinates.isOpen.mem_nhds z.property
  rw [← nhdsWithin_eq_nhds.mpr he]
  apply (eventually_nhds_subtype_iff (P i).coordinates.domain z _).mp
  filter_upwards [U.sumTop_local i z c] with y hy
  exact (U.extended_in i c y.val y.property).trans hy

theorem extended_pull (c : ℂ) (e : Pieces.Arrow (Joint.comparisons st))
    (v : Model d) (hv : v ∈ (C).overlap e) :
    U.extended e.i c v =
      (U.extended e.j c ((C).arrow e v)).compContinuousLinearMap
        (fderiv ℝ ((C).arrow e) v) := by
  have hd : fderiv ℝ ((C).arrow e) v =
      (fderiv ℂ (⇑e.branch.change) v).restrictScalars ℝ :=
    ((change_analytic e hv).differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv
  rw [hd,U.extended_in e.i c _ ((C).overlapSub e hv),
    U.extended_in e.j c _ ((C).mapsTo e hv)]
  exact U.sumTop_pull e hv c

end WP.AlgebraicGeometry.MarkedCurves.Hodge.Character.Atlas.FramedCover
