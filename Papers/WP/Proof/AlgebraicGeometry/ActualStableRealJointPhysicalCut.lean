import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingNoBend
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalRecursion
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingKindWordsAll

/-! All strictly positive boundary data above the two exceptional surfaces. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Pieces WP.External WP.V5.GenuineChildCut MeasureTheory


open Leading Leading.Fixed WP.V5.BoundaryRelabelProposal
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Statements WP.V5.Local.Joint
open WP.Geometry.HyperbolicGaps.Normal
open scoped ENNReal UpperHalfPlane MatrixGroups
variable {S : Fixed}

variable (g : ℕ) (x : ℝ) (L : List ℝ) (hd : 0 < pantsDimension g (L.length + 1))
    (hx : 0 < x) (hL : ∀ y ∈ L, 0 < y)

variable (hr : 1 < pantsDimension g (L.length + 1))

local notation "Y₀" => listSurface g x L hd hx hL
local notation "h₀" => listSurface_pos g x L hd hx hL
local notation "σ₀" => sampleRepresentation (Y₀)
local notation "B₀" => listBoundary g x L hd hx hL


include hd hx hL in
theorem rank_one_multi (ht : pantsDimension g (L.length + 1) = 1) (hm : 1 < L.length + 1) :
    (volumeAt (g,x :: L)).toReal = cutVolume g x L := by
  have h := Trinion.no_bend_rank_one h₀ hd (0 : Fin (L.length + 1)) σ₀ ht hm
  have hv := (interiorMass_zero_iff h₀ hd (0 : Fin (L.length + 1)) σ₀).mpr h
  have h₁ : g = 0 := by unfold pantsDimension at ht; omega
  have h₂ : L.length = 3 := by unfold pantsDimension at ht; omega
  rw [← sub_eq_zero,cutVolume_return g x L hd hx hL,returnAt,hv,ENNReal.toReal_zero,
    h₁,four_twoCut_vanishes x L h₂,sub_zero]

include hx hL in
theorem actualWP_positive_recursion (hc : 2 ≤ WP.complexity g (L.length + 1)) :
    (volumeAt (g,x :: L)).toReal = cutVolume g x L := by
  by_cases hr : 1 < pantsDimension g (L.length + 1)
  · exact actualWP_recursion g x L hx hL hr
  apply rank_one_multi g x L _ hx hL <;>
    unfold WP.complexity at hc <;> unfold pantsDimension at * <;> omega

include hx hL in
theorem actualWP_positive_raw (hc : 2 ≤ WP.complexity g (L.length + 1)) (hg : 0 < g) :
    mass g (x :: L) = rawPieces g x L :=
  actualWP_raw_recursion g x L hx hL
    (by unfold WP.complexity at hc; unfold pantsDimension; omega) hg

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
