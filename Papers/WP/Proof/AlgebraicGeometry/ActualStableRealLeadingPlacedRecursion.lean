import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingPlacedTypes

/-! Actual oriented placements give the physical volume recursion, hence the DVV identity. -/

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






open scoped UpperHalfPlane
variable {S : Fixed}





def HasPlacements (S : Fixed) (hS : ∀ i, 0 < S.L i) (hd : 0 < pantsDimension S.g S.n)
    (i : Fin S.n) (L : List ℝ) (B : BoundaryList S i L) : Prop :=
  ∃ σ : S.Reps, Nonempty (ExitTypes hS hd i σ B) ∧ Nonempty (ReturnTypes hS hd i σ L)

theorem HasPlacements.representatives {hS : ∀ i, 0 < S.L i} {hd : 0 < pantsDimension S.g S.n}
    {i : Fin S.n} {L : List ℝ} {B : BoundaryList S i L}
    (h : HasPlacements S hS hd i L B) : Representatives S hS hd i L := by
  obtain ⟨σ,⟨E⟩,⟨T⟩⟩ := h
  exact placed_representatives hS hd i σ B E T

end Fixed

variable (g : ℕ) (hg : 2 ≤ g) (x : ℝ) (hx : 0 < x) (L : List ℝ) (hL : ∀ t ∈ L, 0 < t)

def tailBoundary : Fixed.BoundaryList (surface g hg x hx L hL) ⟨0, by simp [surface]⟩ L := by
  let f : Fixed.Other L → {j : Fin (L.length + 1) // j ≠ 0} := fun j =>
    ⟨⟨j.val+1,Nat.succ_lt_succ (Finset.mem_range.mp j.property)⟩,
      by intro h; exact Nat.succ_ne_zero _ (congrArg Fin.val h)⟩
  have hi : Injective f := by
    intro j k he
    exact Subtype.ext (Nat.succ.inj (congrArg (fun v => v.val.val) he))
  have hs : Surjective f := by
    rintro ⟨⟨n,hn⟩,h₀⟩
    cases n with
    | zero => exact (h₀ rfl).elim
    | succ n => exact ⟨⟨n,Finset.mem_range.mpr (Nat.lt_of_succ_lt_succ hn)⟩,rfl⟩
  refine ⟨Equiv.ofBijective f ⟨hi,hs⟩,?_⟩
  intro j
  have hj := Finset.mem_range.mp j.property
  rw [getElem!_pos L j.val hj]
  rfl

def PlacedGeometry : Prop :=
  ∀ (g : ℕ) (hg : 2 ≤ g) (x : ℝ) (L : List ℝ), L.length + 1 ≤ 3 * g - 3 →
    ∀ (hx : 0 < x) (hL : ∀ t ∈ L, 0 < t), (surface g hg x hx L hL).HasPlacements
      (surface_positive g hg x hx L hL) (surface_dimension g hg x hx L hL)
        ⟨0, by simp [surface]⟩ L (tailBoundary g hg x hx L hL)

theorem PlacedGeometry.transversal (h : PlacedGeometry) : Transversal :=
  fun g hg x L hl hx hL => (h g hg x L hl hx hL).representatives

theorem PlacedGeometry.length (h : PlacedGeometry) : LengthRecursion :=
  h.transversal.correspondence.marked.length

theorem PlacedGeometry.sorted (h : PlacedGeometry) (a : PhysicalApproximation) : SortedDVV :=
  h.transversal.sorted a

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
