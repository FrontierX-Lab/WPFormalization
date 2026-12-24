import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeRelabel

/-! The reindexing transports the parameter, cutoff weight and frame change as germs. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge.Character.Atlas

open StableReal ComplexEtale

local notation "st" => Newton.stable
local notation "d" => WP.dimension 4 0
local notation "P" => Joint.domains st
local notation "R₀" => Joint.comparisons st
local notation "Idx" => Index (families st)


namespace FramedCover

open Realization

variable (U : FramedCover) (e : Pieces.Arrow (R₀)) {z : Model d} (hz : z ∈ e.branch.change.source)

local notation "x" => source e hz
local notation "y" => target e hz

variable (k : Fin U.n) (a : U.Labels e.j (target e hz) k)
local notation "l" => sheet U (Pieces.Arrow.j e) y k a
local notation "m" => sheet U (Pieces.Arrow.i e) x k (moved U e hz k a)

private theorem param_germ :
    ∀ᶠ t in 𝓝 z, (U.framedTarget e.i x m).param t =
      (U.framedTarget e.j y l).param (e.branch.change t) := by
  filter_upwards [U.composed_germ e hz k a,(U.composed e hz k a).target,
    (U.arrow e.i x m).target] with t he hf hg
  rw [← hg,← he]
  exact hf

private theorem position_germ :
    ∀ᶠ t in 𝓝 z, U.position e.i x m t = U.position e.j y l (e.branch.change t) := by
  let h := (change_analytic e hz).continuousAt
  let j := (U.piece k).target
  let _ := (P j).immersion
  filter_upwards [U.param_germ e hz k a,U.framedTarget_projects e.i x m,
    h.eventually (U.framedTarget_projects e.j y l),(U.chart e.i x m).side,
    h.eventually (U.chart e.j y l).side] with t he hf hg hi hj
  apply (P j).coordinates.injOn hi.2.1 hj.2.1
  apply (cancel_mono (P j).j).mp
  change base j (U.position e.i x m t) = base j (U.position e.j y l (e.branch.change t))
  exact hf.symm.trans ((congrArg (· ≫ (Chart.patch j.1 (U.window k).x).inc) he).trans hg)

theorem relabel_weight (b : U.Sheets e.j y) :
    U.weight e.i x (U.relabel e hz b) =ᶠ[𝓝 z] U.weight e.j y b ∘ e.branch.change := by
  revert b
  apply U.all_labels e hz
  intro k a
  rw [U.relabel_sheet]
  exact (U.position_germ e hz k a).mono fun _ ht => congrArg (U.piece k).weight ht

theorem relabel_frame (b : U.Sheets e.j y) :
    ∀ᶠ t in 𝓝 z, (U.arrow e.i x (U.relabel e hz b)).gauge.frame t =
      (change e hz).gauge.frame t * (U.arrow e.j y b).gauge.frame (e.branch.change t) := by
  revert b
  apply U.all_labels e hz
  intro k a
  rw [U.relabel_sheet]
  filter_upwards [U.composed_germ e hz k a,
    (change e hz).comp_frame (U.pulled e hz k a)] with t ht he
  refine Eq.trans ?_ he
  exact congrArg (Chart.gl _ _) ht.symm

end FramedCover
end WP.AlgebraicGeometry.MarkedCurves.Hodge.Character.Atlas
