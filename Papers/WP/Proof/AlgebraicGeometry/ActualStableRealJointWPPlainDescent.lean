import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPPlainProjection
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPPlainNodalSplit
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckConductorBranch

/-! Recover stable curves from their smooth unmarked parts up to the finite gluing choices. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable

open ComplexEtale WP.Topology
local notation "k₀" => Spec (CommRingCat.of ℂ)
local notation "o" => IsLocalRing.closedPoint ℂ
variable {g n : ℕ}

open TopologicalSpace Deligne.Split WP.Geometry

namespace NodalPieces

variable (hr : 2 < 2 * g + n) (C : Physical.Object g n)

local notation "X" => C.prestable.curve
local notation "q" => C.prestable.projection
local notation "s" => C.prestable.marks

variable [IsReduced C.prestable.curve] [IsNoetherian C.prestable.curve]
    [IsProper C.prestable.projection] [PreconnectedSpace C.prestable.curve]
    [Finite (MarkedFamilyIso C.prestable.projection C.prestable.projection
      C.prestable.marks C.prestable.marks)]
    {m : ℕ} (e : Fin (m + 1) ≃ IrreducibleComponent C.prestable.curve)
    (h : ∃ x, ¬ SmoothAt C.prestable.projection x)

local notation "N" => fun t => actualIntegralSchemeNormalization (actualReducedCurveComponent (e t))
local notation "π" => actualReducedCurveComponentNormalizationMap e
local notation "ν" j:max => Sigma.ι (N) j ≫ (π)
local notation "r" j:max =>
  actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j)) ≫
  actualReducedCurveComponentι (e j) ≫ (q)
local notation "S" j:max => originalNormalizedSpecialPoints (q) e (s) j
local notation "J₀" => Fin (m + 1)
local notation "P₀" => stable_fibre C



set_option maxHeartbeats 900000 in
-- Identify the abstract marked components and the literal normalization before descent.
theorem presents_split :
    (split hr C e h).Presents C (split hr C e h).original := by
  let A := split hr C e h
  refine ⟨fun j => (A.piece j).ground,?_,?_⟩
  · intro t
    obtain ⟨j,p,hp,he⟩ := special_mark (q) e (s) C.prestable.section_eq t
    obtain ⟨i,hi⟩ := leaf_label hr C e h j p hp
    refine ⟨⟨j,i⟩,?_⟩
    change (leaf hr C e h j).model.prestable.marks i ≫ (ν j) = _
    rw [hi,he]
  intro Y b hab
  refine conductor_glue_special (q) (P₀).nodal (P₀).dimension.le e (s) b ?_
  intro j k p u hp hu he
  obtain ⟨i,hi⟩ := leaf_label hr C e h j p hp
  obtain ⟨l,hl⟩ := leaf_label hr C e h k u hu
  subst p u
  exact hab ⟨j,i⟩ ⟨k,l⟩ he

end NodalPieces

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable
