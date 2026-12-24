import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPPlainCountable
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodyCentral
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckConductorSpecial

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


def labels (j : J₀) :=
  actualNormalizedComponentSpecialDivisor (q) e (s) j C.prestable.section_eq

def labelEquiv (j : J₀) : Fin (Nat.card ↥(labels C e j)) ≃ ↥(S j) :=
  let _ : Finite ↥(labels C e j) := actualNormalizedComponentSpecialDivisor_finite
    (q) e (s) j C.prestable.section_eq (P₀).nodal (P₀).dimension.le
  (Finite.equivFin _).symm.trans (actualNormalizedComponentSpecialDivisor_pointEquiv
    (q) e (s) j C.prestable.section_eq (P₀).nodal (P₀).dimension.le)

omit [AlgebraicGeometry.IsReduced C.prestable.curve]
  [AlgebraicGeometry.IsNoetherian C.prestable.curve]
  [IsProper C.prestable.projection]
  [PreconnectedSpace C.prestable.curve] [Finite (MarkedFamilyIso C.prestable.projection
  C.prestable.projection C.prestable.marks C.prestable.marks)] in
theorem base_eq (j : J₀) : (ν j) ≫ (q) = (r j) := by
  rw [actualReducedCurveComponentNormalizationMap,Sigma.ι_comp_desc,Category.assoc]

set_option maxHeartbeats 900000 in
-- The branch model uses the full normalized special divisor and its stability bound.
def leaf (j : J₀) : PlainPiece C := by
  let F := actualNormalizedComponentPrestableFieldFibre (q) e j (P₀).nodal
  let _ : SmoothOfRelativeDimension 1 (r j) :=
    actualReducedCurveComponentNormalization_smoothOfRelativeDimension (q) (P₀).nodal e j
  let _ : Finite ↥(labels C e j) := actualNormalizedComponentSpecialDivisor_finite
    (q) e (s) j C.prestable.section_eq (P₀).nodal (P₀).dimension.le
  have h₀ := Brody.special_nonempty (q) e (s) j (P₀).nodal (P₀).dimension.le h
  let E := labelEquiv C e j
  have hp : 0 < Nat.card ↥(labels C e j) :=
    Nat.zero_le _ |>.trans_lt (E.symm ⟨_,h₀.choose_spec⟩).isLt
  let v := fun i => (E i).val
  have hh := actualNormalizedStableLogarithmicDegreeBound (q) e (s) j (P₀).nodal (P₀).dimension.le
    C.prestable.section_eq hr (P₀).genus
  have hm i : v i ≫ (r j) = 𝟙 _ := by
    rw [← base_eq C e]
    exact (E i).property.1
  let A := Brody.pointed (r j) F v hm (Subtype.val_injective.comp E.injective) hp
  let _ : SmoothOfRelativeDimension 1 A.projection :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (r j))
  refine ⟨_,_,hh,⟨A,Brody.geometric_stable A hh hp⟩,
    SmoothOfRelativeDimension.smooth 1 (r j),ν j,base_eq C e j,?_⟩
  intro p hx
  have hg : p.point ≫ (ν j) ≫ (q) = 𝟙 _ := by rw [base_eq C e]; exact p.ground
  by_contra hf
  obtain ⟨i,hi⟩ := E.surjective ⟨_,(special_iff (q) (P₀).nodal e (s) j p.point hg).mpr hf⟩
  exact hx ⟨i,Surface.ext (congrArg Subtype.val hi)⟩

end NodalPieces

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable
