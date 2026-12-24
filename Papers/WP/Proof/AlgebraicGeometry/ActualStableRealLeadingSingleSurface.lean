import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingWordOrbits
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalBendStable

/-! It suffices to classify gaps on one marked surface for each positive length vector. -/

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





namespace Cuts.Seeds
variable {S : Fixed} {L : List ℝ} {J : Cuts S g L} (U : J.Seeds)

variable {hS : ∀ i, 0 < S.L i} {i : Fin S.n} (ρ : S.Reps)
    (D : MarkedGaps ρ (lift ρ) hS i)

theorem match_of_codes
    (he : range U.edge = range D.edgeCode)
    (hb : range U.bend = range D.bendCode) :
    Nonempty (J.WallMatch (BorderedWP.toMarkedClass ρ) D) := by
  obtain ⟨u, hu⟩ := pair_ranges U.edge_injective D.edgeCode_injective he
  obtain ⟨v, hv⟩ := pair_ranges U.bend_injective D.bendCode_injective hb
  have hw (e : J.Edge) :
      (J.edgeLabel e, J.edgeRead (BorderedWP.toMarkedClass ρ) e) =
        (S.L (D.destination (u e)), D.waist (u e)) := by
    rw [U.read_edge, hu]
    exact (D.signed_edge (u e)).choose_spec.2
  refine ⟨⟨u, v, fun e => congrArg Prod.fst (hw e), fun e => congrArg Prod.snd (hw e), ?_⟩⟩
  intro e
  rw [U.read_bend, hv]
  exact (D.signed_bend (v e)).choose_spec.2

end Cuts.Seeds

def OnOne (S : Fixed) (hS : ∀ i, 0 < S.L i) (hd : 0 < pantsDimension S.g S.n)
    (i : Fin S.n) (L : List ℝ) : Prop :=
  ∃ (J : Cuts S S.g L) (U : J.Seeds) (σ : S.Reps),
    let D := census hS hd i σ
    (∀ p, p ∈ range D.edgeCode ↔ ∃ j, p ∈ (J.A j).members (U.out j)) ∧
    (∀ p, p ∈ range D.bendCode ↔ p ∈ J.B.members U.mid ∨
      ∃ k b, p ∈ (J.C k b).members (U.part k b))

theorem OnOne.corresponds {S : Fixed} {hS : ∀ i, 0 < S.L i}
    {hd : 0 < pantsDimension S.g S.n} {i : Fin S.n} {L : List ℝ}
    (h : OnOne S hS hd i L) : Corresponds S hS hd i L := by
  obtain ⟨J,U,σ,h₁,h₂⟩ := h
  refine ⟨J,fun ρ => U.match_of_codes ρ _ ?_ ?_⟩
  · rw [(census hS hd i ρ).edge_stable (census hS hd i σ) S.F]
    exact Set.ext fun p => (U.edge_range p).trans (h₁ p).symm
  rw [(census hS hd i ρ).bend_stable (census hS hd i σ) S.F]
  exact Set.ext fun p => (U.bend_range p).trans (h₂ p).symm

end Fixed
def SingleSurface : Prop :=
  ∀ (g : ℕ) (hg : 2 ≤ g) (x : ℝ) (L : List ℝ), L.length + 1 ≤ 3 * g - 3 →
    ∀ (hx : 0 < x) (hL : ∀ t ∈ L, 0 < t), (surface g hg x hx L hL).OnOne
      (surface_positive g hg x hx L hL) (surface_dimension g hg x hx L hL) ⟨0, by simp [surface]⟩ L

theorem SingleSurface.correspondence (h : SingleSurface) : WallCorrespondence :=
  fun g hg x L hl hx hL => (h g hg x L hl hx hL).corresponds

theorem SingleSurface.sorted (h : SingleSurface) (a : PhysicalApproximation) : SortedDVV :=
  h.correspondence.sorted a

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
