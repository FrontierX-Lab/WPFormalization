import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingCodeOrbits

/-! Verification of representatives and orbit coverage on one marked surface suffices. -/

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





def Representatives (S : Fixed) (hS : ∀ i, 0 < S.L i) (hd : 0 < pantsDimension S.g S.n)
    (i : Fin S.n) (L : List ℝ) : Prop :=
  ∃ (J : Cuts S S.g L) (U : J.Seeds) (ρ : S.Reps),
    let D := census hS hd i ρ
    (∀ j, (J.A j).represented (U.out j) (range D.edgeCode)) ∧
    J.B.represented U.mid (range D.bendCode) ∧
    (∀ k b, (J.C k b).represented (U.part k b) (range D.bendCode)) ∧
    (∀ e : D.Edge, ∃ j, D.edgeCode e ∈ (J.A j).members (U.out j)) ∧
    (∀ e : D.Bend, D.bendCode e ∈ J.B.members U.mid ∨
      ∃ k b, D.bendCode e ∈ (J.C k b).members (U.part k b))

theorem Representatives.onOne {S : Fixed} {hS : ∀ i, 0 < S.L i}
    {hd : 0 < pantsDimension S.g S.n} {i : Fin S.n} {L : List ℝ}
    (h : Representatives S hS hd i L) : OnOne S hS hd i L := by
  obtain ⟨J,U,ρ,ho,hm,hp,he,hb⟩ := h
  refine ⟨J,U,ρ,fun p => ⟨?_,?_⟩,fun p => ⟨?_,?_⟩⟩
  · rintro ⟨e,rfl⟩
    exact he e
  · rintro ⟨j,hj⟩
    exact (J.A j).members_subset _ _ (edge_orbit hS hd i ρ) (ho j) hj
  · rintro ⟨e,rfl⟩
    exact hb e
  rintro (h|⟨k,b,h⟩)
  · exact J.B.members_subset _ _ (bend_orbit hS hd i ρ) hm h
  exact (J.C k b).members_subset _ _ (bend_orbit hS hd i ρ) (hp k b) h

end Fixed
def Transversal : Prop :=
  ∀ (g : ℕ) (hg : 2 ≤ g) (x : ℝ) (L : List ℝ), L.length + 1 ≤ 3 * g - 3 →
    ∀ (hx : 0 < x) (hL : ∀ t ∈ L, 0 < t), (surface g hg x hx L hL).Representatives
      (surface_positive g hg x hx L hL) (surface_dimension g hg x hx L hL) ⟨0, by simp [surface]⟩ L

theorem Transversal.correspondence (h : Transversal) : WallCorrespondence :=
  fun g hg x L hl hx hL => (h g hg x L hl hx hL).onOne.corresponds

theorem Transversal.sorted (h : Transversal) (a : PhysicalApproximation) : SortedDVV :=
  h.correspondence.sorted a

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
