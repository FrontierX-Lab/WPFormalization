import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPatchAmbient
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreSheetKey
/-! Match the anchor of a lifted disk with the comparison fixed by a sheet label. -/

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

open Collision.FibrePatch

variable {v : Cutoff P} {x : Model d} (D : Patch F (P.curve v.target x))
    (R : P.Pairs) (hx : x ∈ (P v.target).coordinates.domain)

local notation "G" => Arrow.branch (gate D R hx)

theorem gate_germ {i : Index Z} {y : Model d} (hi : D.i = i) (hy : D.x = y)
    {u : P.curve (F.onIndex i) y ⟶ P.curve v.target x} (hu : HEq D.u u)
    (a : SheetKey R (F.onIndex i) v) (hs : y ∈ a.arrow.branch.change.source)
    (ht : y ∈ (P (F.onIndex i)).coordinates.domain)
    (ha : (P.comparisonOfIso ht hx u).Factors (R (F.onIndex i) v.target).span
      (a.arrow.branch.point y)) :
    (G).change =ᶠ[𝓝 y] a.arrow.branch.change := by
  subst i y
  have he := eq_of_heq hu
  subst u
  let J := F.onIndex D.i
  let _ := (R J v.target).affine
  let _ := (P J).affine
  let _ := (R J v.target).left
  let A := a.arrow.branch
  have hp : (G).point D.x = A.point D.x :=
    (G).at_center.trans ((realizes_iso R D.valid hx D.u).unique (D.anchor_spec R hx) ha)
  have hc := (G).change.open_source.eventually_mem (G).center
  have hc' := A.change.open_source.eventually_mem hs
  have hh : (G).point =ᶠ[𝓝 D.x] A.point := by
    apply unique_germ (R J v.target).span.left ((G).regular _ (G).center) (A.regular _ hs) hp
    filter_upwards [hc,hc'] with w hw hw'
    exact ((G).left _ hw).trans (A.left _ hw').symm
  filter_upwards [hc,hc',hh] with w hw hw' hh'
  apply (P v.target).coordinates.injOn ((G).target ((G).change.map_source hw))
    (A.target (A.change.map_source hw'))
  exact ((G).right _ hw).symm.trans ((congrArg (· ≫ (R J v.target).span.right) hh').trans
    (A.right _ hw'))
end Patch

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
