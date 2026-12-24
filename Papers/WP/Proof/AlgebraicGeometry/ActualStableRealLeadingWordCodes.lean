import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingWordSeed

/-! Injectivity on the actual disjoint unions of stabilizer cosets. -/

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






structure Seeds (J : Cuts S g L) where
  out : ↥(Finset.range L.length) → S.Words
  mid : S.Words
  part : ↥(Finset.range (g + 1)) → ↥(Finset.range L.length).powerset → S.Words
  outer : ∀ j, (J.A j).Seed (out j) (fun t => (L[j.val]!, t))
  middle : J.B.Seed mid id
  inner : ∀ k b, (J.C k b).Seed (part k b) id
  distinct : ∀ j j' p, p ∈ (J.A j).members (out j) → p ∈ (J.A j').members (out j') → j = j'
  separate : ∀ k b, Disjoint (J.B.members mid) ((J.C k b).members (part k b))
  pieces : ∀ k b k' b' p, p ∈ (J.C k b).members (part k b) →
    p ∈ (J.C k' b').members (part k' b') → k = k' ∧ b = b'

namespace Seeds

open Occupation

variable (U : J.Seeds)

def edge (e : J.Edge) : S.Words := code (U.out e.1) (J.A e.1) e.2

def split (e : J.Split) : S.Words :=
  code (U.part e.1 e.2.1) (J.C e.1 e.2.1) e.2.2

def bend : J.Bend → S.Words := Sum.elim (code U.mid J.B) U.split

theorem edge_injective : Injective U.edge := by
  rintro ⟨j,e⟩ ⟨k,f⟩ h
  have he := U.distinct j k (U.edge ⟨k,f⟩)
  rw [← Seed.range_code _ (U.outer j), ← Seed.range_code _ (U.outer k)] at he
  obtain rfl := he ⟨e,h⟩ ⟨f,rfl⟩
  exact congrArg (Sigma.mk j) (Seed.one_to_one _ (U.outer j) h)

theorem split_injective : Injective U.split := by
  rintro ⟨k,b,e⟩ ⟨k',b',f⟩ h
  have he := U.pieces k b k' b' (U.split ⟨k',b',f⟩)
  rw [← Seed.range_code _ (U.inner k b), ← Seed.range_code _ (U.inner k' b')] at he
  obtain ⟨rfl,rfl⟩ := he ⟨e,h⟩ ⟨f,rfl⟩
  have ht : e = f := Seed.one_to_one _ (U.inner k b) h
  rw [ht]

theorem bend_injective : Injective U.bend := by
  have hn (e : J.B.Index) (f : J.Split) : code U.mid J.B e ≠ U.split f := by
    have he := U.separate f.1 f.2.1
    rw [← Seed.range_code _ U.middle, ← Seed.range_code _ (U.inner f.1 f.2.1)] at he
    exact fun h => Set.disjoint_left.mp he ⟨e,h⟩ ⟨f.2.2,rfl⟩
  rintro (e|e) (f|f) h
  · exact congrArg Sum.inl (Seed.one_to_one _ U.middle h)
  · exact (hn e f h).elim
  · exact (hn f e h.symm).elim
  exact congrArg Sum.inr (U.split_injective h)

end Seeds

end Cuts

end Fixed
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
