import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingWallMatch

/-! The remaining geometric correspondence involves only cut charts and waist-labelled cosets. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading

open WP.External MeasureTheory WP.V5.GenuineChildCut Filter
open scoped _root_.Topology
variable {g n : ℕ}
open Real
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.WPSource
open WP.V5.BoundaryRelabelProposal
open scoped ENNReal
open Function Set

open WP.Geometry.HyperbolicGaps.Normal WP.V5.Stage1.CoherentLift
namespace Fixed
open WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.Statements

abbrev Reps (S : Fixed) := BorderedWP.MarkedRepresentation S.P S.L

def lift {S : Fixed} (ρ : S.Reps) :=
  classicalLift (Deck (BorderedWP.markedImage ρ)) (BorderedWP.markedImage ρ).property.2

def census {S : Fixed} (hS : ∀ i, 0 < S.L i) (hd : 0 < pantsDimension S.g S.n)
    (i : Fin S.n) (ρ : S.Reps) : MarkedGaps ρ (lift ρ) hS i :=
  (marked_gaps ρ (lift ρ) hS i S.F hd).some

def Corresponds (S : Fixed) (hS : ∀ i, 0 < S.L i) (hd : 0 < pantsDimension S.g S.n)
    (i : Fin S.n) (L : List ℝ) : Prop :=
  ∃ J : Cuts S S.g L, ∀ ρ : S.Reps,
    Nonempty (J.WallMatch (BorderedWP.toMarkedClass ρ) (census hS hd i ρ))

theorem Corresponds.toLocalCut {S : Fixed} {hS : ∀ i, 0 < S.L i}
    {hd : 0 < pantsDimension S.g S.n} {i : Fin S.n} {L : List ℝ}
    (h : Corresponds S hS hd i L) : LocalCut S S.g (S.L i) L := by
  obtain ⟨J, hJ⟩ := h
  refine J.toLocalCut _ (fun y => ?_)
  obtain ⟨ρ, rfl⟩ := Quot.exists_rep y
  exact J.pointwise _ _ (hJ ρ).some

end Fixed

variable (g : ℕ) (hg : 2 ≤ g) (x : ℝ) (hx : 0 < x) (L : List ℝ) (hL : ∀ t ∈ L, 0 < t)
local notation "S" => surface g hg x hx L hL

theorem surface_positive : ∀ i, 0 < (S).L i := by
  have hp : ∀ t ∈ x :: L, 0 < t := by simpa [hx] using hL
  exact fun i => hp _ (List.get_mem _ _)

theorem surface_dimension : 0 < WP.V5.Local.Statements.pantsDimension (S).g (S).n := by
  change 0 < 3 * g + (x :: L).length - 3
  omega

def WallCorrespondence : Prop :=
  ∀ (g : ℕ) (hg : 2 ≤ g) (x : ℝ) (L : List ℝ), L.length + 1 ≤ 3 * g - 3 →
    ∀ (hx : 0 < x) (hL : ∀ t ∈ L, 0 < t), (surface g hg x hx L hL).Corresponds
      (surface_positive g hg x hx L hL) (surface_dimension g hg x hx L hL) ⟨0, by simp [surface]⟩ L

theorem WallCorrespondence.marked (h : WallCorrespondence) : MarkedDecomposition := by
  intro g hg x L hl hx hL
  exact (h g hg x L hl hx hL).toLocalCut

theorem WallCorrespondence.sorted (h : WallCorrespondence) (a : PhysicalApproximation) :
    SortedDVV :=
  h.marked.sorted a

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
