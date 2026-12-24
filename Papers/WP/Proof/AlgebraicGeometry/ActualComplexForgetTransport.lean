import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetChange
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetRoute

/-! Map each source comparison germ through the contracted threefold comparison. -/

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

namespace Projection

variable {P : Pieces Y d} {Q : Pieces Z e} {H : DropSystem g n}
    (F : Projection H Q P) {S : Q.Pairs} (R : P.Pairs)

def changed (S : Q.Pairs) (i j : Index Z) : Change H Q (S i j).span := by
  let _ := (S i j).affine
  let _ := (S i j).left
  exact (change H (S i j).span).some

abbrev Transport (a : Arrow S) (x : Model e) :=
  Route (changed (H := H) S a.i a.j).span (F a.i).chart.span (F a.j).chart.span
    a.branch.point (F a.i).point ((F a.j).point ∘ a.branch.change) x

set_option maxHeartbeats 1400000 in
-- The three compared fibre products are the original, unreplaced charts.
theorem transport (a : Arrow S) {x : Model e} (hx : x ∈ (diagram S).overlap a) :
    Nonempty (F.Transport a x) := by
  let _ := (S a.i a.j).affine
  apply route
  · exact a.branch.regular _ hx
  · exact (F a.i).regular _ (a.branch.source hx)
  · exact precompose ((F a.j).regular _ (a.branch.target (a.branch.change.map_source hx)))
      (a.branch.analytic _ hx)
  · filter_upwards [a.branch.change.open_source.mem_nhds hx] with z hz
    rw [(changed (H := H) S a.i a.j).left,a.branch.left _ hz,(F a.i).left _ (a.branch.source hz)]
  filter_upwards [a.branch.change.open_source.mem_nhds hx] with z hz
  rw [(changed (H := H) S a.i a.j).right,a.branch.right _ hz,Function.comp_apply,
    (F a.j).left _ (a.branch.target (a.branch.change.map_source hz))]

theorem project_point (a : Arrow S) {x : Model e} (hx : x ∈ (diagram S).overlap a)
    (T : F.Transport a x) {v : T.T ⟶ (R (F.onIndex a.i) (F.onIndex a.j)).W}
    (hv : T.chart.span.Factors (R (F.onIndex a.i) (F.onIndex a.j)).span v) :
    ∀ᶠ z in 𝓝 x, (T.path z ≫ v) ≫ (R (F.onIndex a.i) (F.onIndex a.j)).span.left =
      (P (F.onIndex a.i)).coordinates.point (F.onChart a.i z) ∧
      (T.path z ≫ v) ≫ (R (F.onIndex a.i) (F.onIndex a.j)).span.right =
      (P (F.onIndex a.j)).coordinates.point (F.onChart a.j (a.branch.change z)) := by
  filter_upwards [T.second,T.third,a.branch.change.open_source.mem_nhds hx] with z hz hz' hz''
  constructor
  · rw [Category.assoc,hv.1,T.chart.left,← Category.assoc,hz]
    exact (F a.i).right _ (a.branch.source hz'')
  rw [Category.assoc,hv.2.1,T.chart.right,← Category.assoc,hz']
  exact (F a.j).right _ (a.branch.target (a.branch.change.map_source hz''))

end Projection

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
