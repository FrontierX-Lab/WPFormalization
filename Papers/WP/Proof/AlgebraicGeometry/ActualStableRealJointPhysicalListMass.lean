import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalFourPolynomial

/-! The all-genus physical recursion with each discrepancy expressed on the marked quotient. -/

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

include hd in
theorem positive_dimension_stable : WP.Stable g (L.length + 1) := by
  change 0 < 3 * g + (L.length + 1) - 3 at hd
  unfold WP.Stable
  omega

def listSurface : Fixed :=
  ⟨g,L.length + 1,positive_dimension_stable g L hd,(x :: L).get,fun i =>
    (show ∀ t ∈ x :: L, 0 < t from by simpa [hx] using hL) _ (List.get_mem (x :: L) i) |>.le⟩

local notation "Y₀" => listSurface g x L hd hx hL

theorem listSurface_pos : ∀ i, 0 < (Y₀).L i :=
  fun i => (show ∀ t ∈ x :: L, 0 < t from by simpa [hx] using hL) _
    (List.get_mem (x :: L) i)

local notation "h₀" => listSurface_pos g x L hd hx hL
local notation "σ₀" => sampleRepresentation (Y₀)

def exitAt (j : Fin L.length) :=
  (destinationFibre h₀ hd (0 : Fin (L.length + 1)) σ₀ (allAfter L.length j)).toReal

def returnAt :=
  (interiorMass h₀ hd (0 : Fin (L.length + 1)) σ₀).toReal

theorem exitAt_pos (j : Fin L.length) : 0 < exitAt g x L hd hx hL j :=
  ENNReal.toReal_pos (destinationFibre_pos _ _ _ _ _).ne' (destinationFibre_finite _ _ _ _ _)

include hd hx hL in
theorem listSurface_volume :
    (volumeAt (g,x :: L)).toReal =
      (∑ j, exitAt g x L hd hx hL j) + returnAt g x L hd hx hL := by
  have hs : 2 < 2 * g + (x :: L).length := positive_dimension_stable g L hd
  rw [volumeAt,ite_eq_left hs]
  exact actualWP_grouped_real h₀ hd (0 : Fin (L.length + 1)) σ₀ (allAfter L.length)

def orbitDiscrepancy :=
  (∑ j, (exitAt g x L hd hx hL j - oneCutVolume g x L j)) +
    (returnAt g x L hd hx hL - twoCutVolume g x L)

theorem cutVolume_discrepancy :
    (volumeAt (g,x :: L)).toReal - cutVolume g x L = orbitDiscrepancy g x L hd hx hL := by
  rw [listSurface_volume g x L hd hx hL,cutVolume,orbitDiscrepancy,Finset.sum_sub_distrib]
  ring


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
