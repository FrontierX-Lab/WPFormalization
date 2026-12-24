import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPatchThickening

/-! Center the base comparison at the prescribed marked isomorphism of the disk. -/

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

variable {j : Index Y} {x : Model d} (D : Patch F (P.curve j x))
    (R : P.Pairs) (hx : x ∈ (P j).coordinates.domain)

local notation "J" => F.onIndex D.i
local notation "A" => R J j

theorem valid : D.x ∈ (P J).coordinates.domain := by
  have h := F.mapsChart D.i (D.lands 0)
  rw [D.projects _ (mem_closedBall_self D.disk.pos.le)] at h
  exact h

def anchor : Point (A).W := (realizes_iso R D.valid hx D.u).exists.choose

theorem anchor_spec : (P.comparisonOfIso D.valid hx D.u).Factors (A).span (D.anchor R hx) :=
  (realizes_iso R D.valid hx D.u).exists.choose_spec

def gate : Arrow R :=
  ⟨J,j,D.x,x,D.anchor R hx,D.valid,hx,(D.anchor_spec R hx).1,(D.anchor_spec R hx).2.1⟩

local notation "G" => Arrow.branch (gate D R hx)

def back : Model d → Model d := (G).change.symm

theorem back_at : D.back R hx x = D.x := by
  have he : (G).change D.x = x := (G).maps_center
  exact (congrArg (G).change.symm he.symm).trans ((G).change.left_inv (G).center)

theorem back_near :
    AnalyticAt ℂ (D.back R hx) x ∧ (G).change ∘ D.back R hx =ᶠ[𝓝 x] id := by
  have h : x ∈ (G).change.target := by
    have he : (G).change D.x = x := (G).maps_center
    exact (congrArg (· ∈ (G).change.target) he).mp ((G).change.map_source (G).center)
  refine ⟨(G).analytic_inv x h,?_⟩
  exact ((G).change.open_target.eventually_mem h).mono fun _ hy => (G).change.right_inv hy
end Patch

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
