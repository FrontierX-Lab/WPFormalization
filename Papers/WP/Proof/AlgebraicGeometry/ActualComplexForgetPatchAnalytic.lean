import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetProductLift
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPatchRoute

/-! Analyticity of the route to the common curve, before changing parameters. -/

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

local notation "L" => MarkedChartSpan.right (ComparisonChart.span (Landing.chart (F D.i)))
local notation "M" => MarkedChartSpan.left (Pair.span A)
local notation "B" => pullback.fst L M
local notation "V" => pullback.snd L M

local notation "G" => Arrow.branch (gate D R hx)

theorem route_analytic {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) D.disk.r) :
    AnalyticPoints (D.route R hx) (D.a z) := by
  let _ := (A).affine
  let _ := (A).left
  let _ := (P J).affine
  have ht := D.passage R hx hz
  have hf := F.analytic _ _ (D.lands z)
  have hg := precompose ((G).regular _ ht.self_of_nhds.2) hf
  obtain ⟨a,ha,ha'⟩ := lift_product L M ((F D.i).regular _ (D.lands z)) hg
    (ht.mono fun _ h => h.1)
  have h : a =ᶠ[𝓝 (D.a z)] D.route R hx := by
    filter_upwards [ha',ht] with y hy hy'
    have hw := D.route_spec R hx hy'.1
    exact pullback.hom_ext (hy.1.trans hw.1.symm) (hy.2.trans hw.2.symm)
  unfold AnalyticPoints RegularNear at *
  filter_upwards [ha,h.eventuallyEq_nhds] with t ha h
  intro r
  apply (ha r).congr
  filter_upwards [h] with y hy
  rw [hy]

theorem route_base {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) D.disk.r) :
    ∀ᶠ y in 𝓝 (D.a z),
      D.route R hx y ≫ D.place R ≫ (P.family j).family.prestable.projection =
        (P j).coordinates.point ((G).change (F.onChart D.i y)) := by
  filter_upwards [D.passage R hx hz] with y hy
  rw [D.place_base,← Category.assoc,(D.route_spec R hx hy.1).2]
  exact (G).right _ hy.2
end Patch

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
