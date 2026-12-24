import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingWordCodes

/-! Reconstruct the labelled gap matching from a union of actual word orbits. -/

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




namespace Cuts
variable {S : Fixed} {L : List ℝ} {J : Cuts S g L}


namespace Seeds
open Occupation
variable (U : J.Seeds)

theorem read_edge (e : J.Edge) (y : S.X) :
    (J.edgeLabel e, J.edgeRead y e) = readWords (S := S) y (U.edge e) :=
  Seed.reading _ (U.outer e.1) e.2 y

theorem read_bend (e : J.Bend) (y : S.X) :
    J.bendRead y e = readWords (S := S) y (U.bend e) := by
  rcases e with e | ⟨k,b,f⟩
  · exact Seed.reading _ U.middle e y
  exact Seed.reading _ (U.inner k b) f y

theorem pair_ranges {X Y Z : Type} {f : X → Z} {g : Y → Z} (hf : Injective f)
    (hg : Injective g) (h : range f = range g) :
    ∃ e : X ≃ Y, ∀ x, f x = g (e x) := by
  have he (x : X) : ∃ y, f x = g y := by
    obtain ⟨y,hy⟩ := (show f x ∈ range g by rw [← h]; exact mem_range_self _)
    exact ⟨y, hy.symm⟩
  choose u hu using he
  have hi : Injective u := fun x y e => hf (by rw [hu, hu y, e])
  have hs : Surjective u := by
    intro y
    obtain ⟨x,hx⟩ := (show g y ∈ range f by rw [h]; exact mem_range_self _)
    exact ⟨x, hg ((hu x).symm.trans hx)⟩
  exact ⟨Equiv.ofBijective u ⟨hi, hs⟩, hu⟩

variable {hS : ∀ i, 0 < S.L i} {i : Fin S.n} (ρ : S.Reps)
    (D : MarkedGaps ρ (lift ρ) hS i)

theorem match_of_ranges
    (he : range U.edge = range D.edgeWord)
    (hb : range U.bend = range D.bendWord) :
    Nonempty (J.WallMatch (BorderedWP.toMarkedClass ρ) D) := by
  obtain ⟨u, hu⟩ := pair_ranges U.edge_injective D.edgeWord_injective he
  obtain ⟨v, hv⟩ := pair_ranges U.bend_injective D.bendWord_injective hb
  have hw (e : J.Edge) :
      (J.edgeLabel e, J.edgeRead (BorderedWP.toMarkedClass ρ) e) =
        (S.L (D.destination (u e)), D.waist (u e)) := by
    rw [U.read_edge, hu]
    exact (D.exit_trace (u e)).choose_spec.2
  refine ⟨⟨u, v, fun e => congrArg Prod.fst (hw e), fun e => congrArg Prod.snd (hw e), ?_⟩⟩
  intro e
  rw [U.read_bend, hv]
  exact (D.bend_trace (v e)).choose_spec.2

end Seeds

end Cuts

end Fixed
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
