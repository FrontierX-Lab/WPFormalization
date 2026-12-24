import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPatchFamily

/-! Ordinary analytic coordinates of dimension d+1 on the total curve along a smooth fibre. -/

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

variable {j : Index Y} {x : Model d} [Smooth (P.curve j x).prestable.projection]

local notation "Y₀" => Pieces.family P j

theorem over_smooth (v : Point (Y₀).family.prestable.curve)
    (hv : v ≫ (Y₀).family.prestable.projection = (P j).coordinates.point x) :
    letI := (Y₀).family.prestable.lfp
    v (IsLocalRing.closedPoint ℂ) ∈ (Y₀).family.prestable.projection.smoothLocus := by
  let _ := (Y₀).family.prestable.lfp
  let _ := (Y₀).family.prestable.proper
  have h := Submersion.good_of_smooth (Y₀).family ((P j).coordinates.point x)
    (inferInstanceAs (Smooth (P.curve j x).prestable.projection))
  apply (mem_actualProperFibreContainedOpen (Y₀).family.prestable.projection _ _).mp h
  exact congrArg (fun b : Point (Y₀).base => b (IsLocalRing.closedPoint ℂ)) hv

variable [∀ a, SmoothOfRelativeDimension d (Y a).ground]

theorem ground_dimension : SmoothOfRelativeDimension d (Y₀).ground := by
  let _ := (P j).immersion
  have h : SmoothOfRelativeDimension (0 + d) ((P j).j ≫ (Y j.1).ground) := by infer_instance
  rw [zero_add] at h
  exact h
end Patch

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
