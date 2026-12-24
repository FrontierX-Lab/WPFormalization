import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeRelabelBase

/-! Comparison of branches on a neighbourhood after relabelling. -/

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

private theorem unique_lift {S T : Scheme.{0}} {q : T ⟶ S} {c : Model d → Point S}
    {b u : Model d → Point T}
    (h : PointLift q c z (u z) u) (hb : PointLift q c z (b z) b) (he : b z = u z) :
    ∀ᶠ t in 𝓝 z, b t = u t := by
  refine h.unique (p := id) (c := b) tendsto_id ?_ hb.projects
  intro r
  rw [← he]
  exact ((show RegularNear _ z from hb.analytic).self_of_nhds r).continuousAt

theorem composed_center :
    (U.composed e hz k a).branch z = (U.arrow e.i x m).branch z := by
  rw [composed, Arrow.comp_center,U.arrow_point]
  let F := sourceFrame e hz
  let G := targetFrame e hz
  let H := U.atTarget k a.1
  refine Eq.trans ?_ (F.point_comp G H (iso e hz) a.2)
  apply congrArg (· ≫ Chart.composition F.center G.center H.center)
  unfold Frame.pair
  apply pullback.hom_ext
  · rw [pullback.lift_fst]
    exact (change_point e hz).trans (pullback.lift_fst _ _ (F.compatible G H (iso e hz) a.2)).symm
  · rw [pullback.lift_snd]
    exact (U.pulled_point e hz k a).trans
      (pullback.lift_snd _ _ (F.compatible G H (iso e hz) a.2)).symm

theorem composed_germ :
    ∀ᶠ t in 𝓝 z, (U.composed e hz k a).branch t = (U.arrow e.i x m).branch t := by
  exact unique_lift (z := z) (q := Chart.source (A e hz).x (U.window k).x)
    (b := (U.composed e hz k a).branch) (u := (U.arrow e.i x m).branch)
    (c := (A e hz).param) (U.arrow e.i x m).lift (U.composed e hz k a).lift
    (U.composed_center e hz k a)

end FramedCover
end WP.AlgebraicGeometry.MarkedCurves.Hodge.Character.Atlas
