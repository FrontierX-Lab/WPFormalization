import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingPlacement

/-! The prescribed exterior label is constant on every representation of an edge. -/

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


open OrderTrace BasedPair

variable (hS : ∀ i, 0 < S.L i) (hd : 0 < pantsDimension S.g S.n)
    (i : Fin S.n) (σ : S.Reps)
local notation "D" => census hS hd i σ

theorem edge_actual (e : (D).Edge) :
    Actual (S := S) (MulAction.stabilizer S.G ((D).edgeCode e)) :=
  ⟨hS,hd,i,σ,_,rfl,Or.inl (mem_range_self e)⟩

theorem bend_actual (p : S.Words) (h : p ∈ range (D).bendCode) :
    Actual (S := S) (MulAction.stabilizer S.G p) :=
  ⟨hS,hd,i,σ,p,rfl,Or.inr h⟩

theorem edge_fst (e : (D).Edge) (y : S.X) :
    (readWords (S := S) y ((D).edgeCode e)).1 = S.L ((D).destination e) := by
  obtain ⟨ρ,rfl⟩ := Quot.exists_rep y
  let F := census hS hd i ρ
  have hp : (D).edgeCode e ∈ range F.edgeCode := by
    rw [← (D).edge_stable F S.F]
    exact mem_range_self _
  obtain ⟨f,hf⟩ := hp
  obtain ⟨a,b,h,hb⟩ := (D).edge_destination e
  obtain ⟨c,d,h',hd'⟩ := F.edge_destination f
  obtain ⟨v,_,hv⟩ := label_eq.mp (h.trans (hf.symm.trans h'.symm))
  rw [hv] at hd'
  have hu := returns_unique (returns_conj hb v) hd'
  rw [← hf,hu]
  exact congrArg Prod.fst (F.edge_axis f).2

theorem edge_orbits_apart (e f : (D).Edge) (p : S.Words)
    (h : p ∈ MulAction.orbit S.G ((D).edgeCode e))
    (k : p ∈ MulAction.orbit S.G ((D).edgeCode f)) :
    (D).destination e = (D).destination f := by
  obtain ⟨u,rfl⟩ := h
  obtain ⟨v,hv⟩ := k
  change v • (D).edgeCode f = u • (D).edgeCode e at hv
  exact (D).edge_destination_mark S.M e f (v⁻¹ * u) (by rw [mul_smul,← hv,inv_smul_smul])

end Fixed
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
