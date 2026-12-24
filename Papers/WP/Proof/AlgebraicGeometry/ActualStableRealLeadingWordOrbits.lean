import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingWordMatch

/-! Set-level orbit decompositions give the geometric input to the DVV argument. -/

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

theorem edge_range (p : S.Words) :
    p ∈ range U.edge ↔ ∃ j, p ∈ (J.A j).members (U.out j) := by
  constructor
  · rintro ⟨⟨j,e⟩, rfl⟩
    refine ⟨j,?_⟩
    rw [← Seed.range_code _ (U.outer j)]
    exact ⟨e,rfl⟩
  rintro ⟨j,h⟩
  rw [← Seed.range_code _ (U.outer j)] at h
  obtain ⟨e,rfl⟩ := h
  exact ⟨⟨j,e⟩,rfl⟩

theorem bend_range (p : S.Words) :
    p ∈ range U.bend ↔ p ∈ J.B.members U.mid ∨
      ∃ k b, p ∈ (J.C k b).members (U.part k b) := by
  rw [← Seed.range_code _ U.middle]
  constructor
  · rintro ⟨e | ⟨k,b,f⟩, rfl⟩
    · exact Or.inl ⟨e,rfl⟩
    right
    refine ⟨k,b,?_⟩
    rw [← Seed.range_code _ (U.inner k b)]
    exact ⟨f,rfl⟩
  rintro (⟨e,rfl⟩ | ⟨k,b,h⟩)
  · exact ⟨Sum.inl e, rfl⟩
  rw [← Seed.range_code _ (U.inner k b)] at h
  obtain ⟨e,rfl⟩ := h
  exact ⟨Sum.inr ⟨k,b,e⟩,rfl⟩

end Seeds
end Cuts

def Decomposes (S : Fixed) (hS : ∀ i, 0 < S.L i) (hd : 0 < pantsDimension S.g S.n)
    (i : Fin S.n) (L : List ℝ) : Prop :=
  ∃ (J : Cuts S S.g L) (U : J.Seeds), ∀ ρ : S.Reps,
    let D := census hS hd i ρ
    (∀ p, p ∈ range D.edgeWord ↔ ∃ j, p ∈ (J.A j).members (U.out j)) ∧
    (∀ p, p ∈ range D.bendWord ↔ p ∈ J.B.members U.mid ∨
      ∃ k b, p ∈ (J.C k b).members (U.part k b))

theorem Decomposes.corresponds {S : Fixed} {hS : ∀ i, 0 < S.L i}
    {hd : 0 < pantsDimension S.g S.n} {i : Fin S.n} {L : List ℝ}
    (h : Decomposes S hS hd i L) : Corresponds S hS hd i L := by
  obtain ⟨J,U,h⟩ := h
  refine ⟨J, fun ρ => U.match_of_ranges ρ _ ?_ ?_⟩
  · exact Set.ext fun p => (U.edge_range p).trans ((h ρ).1 p).symm
  exact Set.ext fun p => (U.bend_range p).trans ((h ρ).2 p).symm

end Fixed
def WordOrbits : Prop :=
  ∀ (g : ℕ) (hg : 2 ≤ g) (x : ℝ) (L : List ℝ), L.length + 1 ≤ 3 * g - 3 →
    ∀ (hx : 0 < x) (hL : ∀ t ∈ L, 0 < t), (surface g hg x hx L hL).Decomposes
      (surface_positive g hg x hx L hL) (surface_dimension g hg x hx L hL) ⟨0, by simp [surface]⟩ L

theorem WordOrbits.correspondence (h : WordOrbits) : WallCorrespondence :=
  fun g hg x L hl hx hL => (h g hg x L hl hx hL).corresponds

theorem WordOrbits.sorted (h : WordOrbits) (a : PhysicalApproximation) : SortedDVV :=
  h.correspondence.sorted a

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
