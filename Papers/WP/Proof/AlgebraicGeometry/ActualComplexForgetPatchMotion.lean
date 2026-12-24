import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskRelativeCover
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPatchChange

/-! The moving transition maps satisfy the cocycle identity and are holomorphic in all variables. -/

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
    (E : Patch F (P.curve j x)) (R : P.Pairs) (hx : x ∈ (P j).coordinates.domain)


variable (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
  [Smooth (P.curve j x).prestable.projection]


include R hx he hY hZ

variable [∀ a, SmoothOfRelativeDimension d (Y a).ground]

local notation "H₀" => familyPoint D R hx he hY hZ

local notation "H₁" => familyPoint E R hx he hY hZ
local notation "K₁" => recover E R hx he hY hZ

open Moving.FibreIntegral

local notation "N" => cross D E R hx he hY hZ

theorem cross_overlap {z : ℂ} (hz : z ∈ D.disk.overlap E.disk) :
    AnalyticAt ℂ (N) (x,z) ∧ (H₁) ∘ (N) =ᶠ[𝓝 (x,z)] (H₀) := by
  obtain ⟨ht,h⟩ := D.disk.moves E.disk hz
  exact D.cross_chart E R hx he hY hZ (ball_subset_closedBall hz.1) (ball_subset_closedBall ht) h

theorem cross_cocycle (B : Patch F (P.curve j x)) {z : ℂ} (hz : z ∈ D.disk.overlap E.disk) :
    D.cross B R hx he hY hZ =ᶠ[𝓝 (x,z)] E.cross B R hx he hY hZ ∘ (N) := by
  filter_upwards [(D.cross_overlap E R hx he hY hZ hz).2] with t ht
  rw [Function.comp_apply] at ht
  change (t.1,(B.recover R hx he hY hZ ((H₀) t)).2) =
    (t.1,(B.recover R hx he hY hZ ((H₁) ((N) t))).2)
  rw [ht]

def movingChange : Relative.Change (Hermitian.J d) x where
  coord := D.disk.change E.disk
  F := N
  fst _ := rfl
  fibre z hz := by
    obtain ⟨ht,h⟩ := D.disk.moves E.disk hz
    exact D.cross_at E R hx he hY hZ (ball_subset_closedBall hz.1) (ball_subset_closedBall ht) h
  hol z hz := (D.disk.transfer_analytic E.disk hz).differentiableAt
  smooth z hz := by
    filter_upwards [(D.cross_overlap E R hx he hY hZ hz).1.eventually_analyticAt] with y hy
    exact hy.contDiffAt.restrict_scalars ℝ
  linear z hz := by
    filter_upwards [(D.cross_overlap E R hx he hY hZ hz).1.eventually_analyticAt] with y hy
    intro v
    rw [hy.differentiableAt.fderiv_restrictScalars ℝ]
    exact map_smul (fderiv ℂ (N) y) Complex.I v
end Patch

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
