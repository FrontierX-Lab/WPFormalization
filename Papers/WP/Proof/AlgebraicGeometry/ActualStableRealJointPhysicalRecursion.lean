import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalListBound
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingKindWordsAll

/-! The actual WP length recursion has no missing term in cuff rank at least two. -/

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

open Leading.Fixed.Trinion

theorem actualWP_returns (h : ∀ j, 0 < S.L j) (d : 0 < pantsDimension S.g S.n)
    (i : Fin S.n) (σ : S.Reps) (r : 1 < pantsDimension S.g S.n)
    (B : BoundaryList S i L) :
    (interiorMass h d i σ).toReal = twoCutVolume S.g (S.L i) L := by
  rw [interiorMass_iff h d i σ r B]
  intro k hk
  obtain ⟨hg,hs⟩ := typeVolume_stable S.g (h i) L k hk
  exact kind_realized h d i σ B k hg hs

theorem actualWP_missing_zero :
    missingMass h₀ hd (0 : Fin (L.length + 1)) σ₀ hr B₀ = 0 := by
  rw [missingMass_zero_iff]
  intro k hk
  rw [returnKind_mem]
  obtain ⟨hg,hs⟩ := typeVolume_stable g hx L k hk
  exact kind_realized h₀ hd (0 : Fin (L.length + 1)) σ₀ B₀ k hg hs

include hx hL hr in
theorem actualWP_recursion :
    (volumeAt (g,x :: L)).toReal = cutVolume g x L := by
  let d : 0 < pantsDimension g (L.length + 1) := by omega
  rw [← actualWP_missing g x L d hx hL hr,actualWP_missing_zero,add_zero]

include hx hL hr in
theorem actualWP_raw_recursion (hg : 0 < g) :
    mass g (x :: L) = rawPieces g x L := by
  rw [← volumeAt_mass,physicalRaw_scale hg,actualWP_recursion g x L hx hL hr]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
