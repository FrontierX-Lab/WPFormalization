import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeRelabelWeight
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeSheetTrace

/-! Naturality of the nine-form on every tuple of supported comparison sheets. -/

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

variable (a b : U.Sheets e.j (target e hz))

theorem step_germ :
    ∀ᶠ t in 𝓝 z, (U.step e.i x (U.relabel e hz a) (U.relabel e hz b)).gauge.frame t =
      (U.step e.j y a b).gauge.frame (e.branch.change t) := by
  filter_upwards [U.step_frame e.i x (U.relabel e hz a) (U.relabel e hz b),
    U.relabel_frame e hz a,U.relabel_frame e hz b,
    (change_analytic e hz).continuousAt.eventually (U.step_frame e.j y a b)]
      with t he ha hb ht
  rw [he,ha,hb,ht,mul_inv_rev,mul_assoc,inv_mul_cancel_left]

private theorem gauge_diff {u : Model d} {f g : Gauge u}
    (h : ∀ᶠ t in 𝓝 u, f.frame t = g.frame t) : f.diff = g.diff := by
  ext j k
  have he : (fun t => (f.frame t).val j k) =ᶠ[𝓝 u] (fun t => (g.frame t).val j k) := by
    filter_upwards [h] with t ht
    rw [ht]
  simp only [Gauge.diff,Matrix.of_apply,he.fderiv_eq]

private theorem gauge_back {u : Model d} {f g : Gauge u}
    (h : ∀ᶠ t in 𝓝 u, f.frame t = g.frame t) : f.back = g.back := by
  rw [Gauge.back,Gauge.back,h.self_of_nhds]

theorem relabel_diff :
    (U.step e.i x (U.relabel e hz a) (U.relabel e hz b)).gauge.diff =
      ((U.step e.j y a b).gauge.pull (φ := e.branch.change) (u := z) (change_analytic e hz)).diff :=
  gauge_diff (U.step_germ e hz a b)

theorem relabel_back :
    (U.step e.i x (U.relabel e hz a) (U.relabel e hz b)).gauge.back =
      ((U.step e.j y a b).gauge.pull (φ := e.branch.change) (u := z) (change_analytic e hz)).back :=
  gauge_back (U.step_germ e hz a b)

theorem relabel_cochain (b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ : U.Sheets e.j y) :
    U.cochain e.i x (U.relabel e hz b₀) (U.relabel e hz b₁) (U.relabel e hz b₂)
      (U.relabel e hz b₃) (U.relabel e hz b₄) (U.relabel e hz b₅) (U.relabel e hz b₆)
      (U.relabel e hz b₇) (U.relabel e hz b₈) (U.relabel e hz b₉) =
    restrict (fderiv ℂ (⇑e.branch.change) z) (U.cochain e.j y b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉) := by
  unfold cochain traceNine
  rw [cup_pull (change_analytic e hz)]
  simp only [cup,List.map_cons,List.map_nil,wedge,undo,relabel_diff,relabel_back]

end FramedCover
end WP.AlgebraicGeometry.MarkedCurves.Hodge.Character.Atlas
