import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingOccupation

/-! All coset labels of the external and directed internal cuts. -/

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

namespace Cuts
variable {S : Fixed} {L : List ℝ} (J : Cuts S g L)

abbrev Edge := Σ j, (J.A j).Index
abbrev Split := Σ k, Σ I, (J.C k I).Index
abbrev Bend := J.B.Index ⊕ J.Split

def edgeLabel (p : J.Edge) := L[p.1.val]!
def edgeRead (y : S.X) (p : J.Edge) := (J.A p.1).read p.2 y
def bendRead (y : S.X) : J.Bend → ℝ × ℝ :=
  Sum.elim (fun b => J.B.read b y) (fun p => (J.C p.1 p.2.1).read p.2.2 y)

def outer (x : ℝ) (j : ℕ) : S.X → ℝ≥0∞ :=
  if h : j ∈ Finset.range L.length then (J.A ⟨j, h⟩).series (edge x L[j]!) else 0

def middle (x : ℝ) := J.B.series (inside x)

def inner (x : ℝ) (k : ℕ) (I : Finset ℕ) : S.X → ℝ≥0∞ :=
  if h : k ∈ Finset.range (g + 1) then
    if h' : I ∈ (Finset.range L.length).powerset then
      (J.C ⟨k, h⟩ ⟨I, h'⟩).series (inside x)
    else 0
  else 0

theorem outer_sum (x : ℝ) (y : S.X) :
    (∑' e : J.Edge, edge x (J.edgeLabel e) (J.edgeRead y e)) =
      ∑ j ∈ Finset.range L.length, J.outer x j y := by
  rw [← Finset.tsum_subtype _ (fun j => J.outer x j y)]
  refine (ENNReal.tsum_sigma (β := fun j => (J.A j).Index)
    (fun j b => edge x L[j.val]! ((J.A j).read b y))).trans ?_
  exact tsum_congr fun j => by rw [outer, dite_eq_left j.property]; rfl

theorem inner_sum (x : ℝ) (y : S.X) :
    (∑' e : J.Split, inside x (J.bendRead y (.inr e))) =
      ∑ k ∈ Finset.range (g + 1), ∑ I ∈ (Finset.range L.length).powerset, J.inner x k I y := by
  rw [← Finset.tsum_subtype _ (fun k =>
    ∑ I ∈ (Finset.range L.length).powerset, J.inner x k I y)]
  refine (ENNReal.tsum_sigma (β := fun k => Σ I, (J.C k I).Index)
    (fun k p => inside x ((J.C k p.1).read p.2 y))).trans ?_
  apply tsum_congr
  intro k
  rw [← Finset.tsum_subtype _ (fun I => J.inner x k.val I y)]
  refine (ENNReal.tsum_sigma (β := fun I => (J.C k I).Index)
    (fun I b => inside x ((J.C k I).read b y))).trans ?_
  exact tsum_congr fun I => by rw [inner, dite_eq_left k.property, dite_eq_left I.property]; rfl

end Cuts
end Fixed

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
