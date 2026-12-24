import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetTotalArrow
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPatchIdentified

/-! One atlas branch relates the two moving lifts on an entire neighbourhood. -/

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

variable {j : Index Y} {x : Model d}

variable (D : Patch F (P.curve j x)) (R : P.Pairs) (hx : x ∈ (P j).coordinates.domain)
    (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    [Smooth (P.curve j x).prestable.projection]

local notation "S₀" => sheet D R hx he hY hZ
local notation "H₀" => familyPoint D R hx he hY hZ

variable (E : Patch F (P.curve j x)) [∀ a, SmoothOfRelativeDimension d (Y a).ground]

local notation "N" => cross D E R hx he hY hZ
local notation "S₁" => sheet E R hx he hY hZ

include R hx he hY hZ in
theorem branch_near (B : Q.Pairs) {z : ℂ} (hz : z ∈ D.disk.overlap E.disk) :
    ∃ a : Arrow B, a.i = D.i ∧ a.j = E.i ∧ (S₀) (x,z) ∈ a.branch.change.source ∧
      a.branch.change ∘ (S₀) =ᶠ[𝓝 (x,z)] (S₁) ∘ (N) := by
  obtain ⟨ht,h⟩ := D.disk.moves E.disk hz
  have hd := ball_subset_closedBall hz.1
  have he' := ball_subset_closedBall ht
  have hc := D.cross_at E R hx he hY hZ hd he' h
  apply arrow_germ_total B (D.sheet_near R hx he hY hZ hd).1
  · apply AnalyticAt.comp _ (D.cross_overlap E R hx he hY hZ hz).1
    rw [hc]
    exact (E.sheet_near R hx he hY hZ he').1
  · exact (D.sheet_near R hx he hY hZ hd).2.self_of_nhds.1
  · rw [Function.comp_apply,hc]
    exact (E.sheet_near R hx he hY hZ he').2.self_of_nhds.1
  · exact D.agrees_near R hx he hY hZ E hz
end Patch

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
