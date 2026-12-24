import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingFixedEdges

/-! Classification of oriented returns by the connected or ordered separating type. -/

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




variable (hS : ∀ i, 0 < S.L i) (hd : 0 < pantsDimension S.g S.n)
    (i : Fin S.n) (σ : S.Reps)
local notation "D" => census hS hd i σ

abbrev Kind (g : ℕ) (L : List ℝ) :=
  Option (↥(Finset.range (g + 1)) × ↥(Finset.range L.length).powerset)

def kindData (g : ℕ) (L : List ℝ) : Kind g L → ℝ × ℝ → Description
  | none => nonseparating g L
  | some (k,b) => separating g k.val (fun i => decide (i ∈ b.val)) L

def vacant (V : ℝ × ℝ → Description) :=
  ∀ t, ∃ a ∈ (V t).children, ¬ WP.Stable a.1 a.2.length

/-- The only input about marks on an interior term is that their orbits are
classified by the oriented complementary topological type. -/
structure ReturnTypes (L : List ℝ) where
  kind : (D).Bend → Kind S.g L
  equivalent : ∀ e f, kind e = kind f ↔ ∃ u : S.G, u • (D).bendCode e = (D).bendCode f
  places : ∀ k : Kind S.g L, (vacant (kindData S.g L k) ∧ ∀ e, kind e ≠ k) ∨
    ∃ e, kind e = k ∧ Nonempty (Placement S quadrant (kindData S.g L k) ((D).bendCode e) id)

namespace ReturnTypes

variable {hS hd i σ} {L : List ℝ} (T : ReturnTypes hS hd i σ L)

def codes (k : Kind S.g L) : Set S.Words :=
  {p | ∃ e, T.kind e = k ∧ (D).bendCode e = p}

theorem codes_disjoint {k j : Kind S.g L} {p : S.Words}
    (h : p ∈ T.codes k) (h' : p ∈ T.codes j) : k = j := by
  obtain ⟨e,he,rfl⟩ := h
  obtain ⟨f,hf,h⟩ := h'
  rw [(D).bendCode_injective h,he] at hf
  exact hf

theorem codes_orbit (e : (D).Bend) : MulAction.orbit S.G ((D).bendCode e) = T.codes (T.kind e) := by
  ext p
  constructor
  · intro hp
    obtain ⟨f,hf⟩ := bend_orbit hS hd i σ (mem_range_self e) hp
    exact ⟨f,((T.equivalent e f).mpr (hf.symm ▸ hp)).symm,hf⟩
  rintro ⟨f,hf,rfl⟩
  exact (T.equivalent e f).mp hf.symm

theorem assigned (k : Kind S.g L) : ∃ (A : Occupation S quadrant (kindData S.g L k)) (w : S.Words),
    A.Seed w id ∧ A.represented w (range (D).bendCode) ∧ A.members w = T.codes k := by
  rcases T.places k with ⟨h,hk⟩|⟨e,he,⟨A⟩⟩
  · refine ⟨.empty h,BasedPair.label 1 1,trivial,trivial,?_⟩
    exact (Set.eq_empty_iff_forall_notMem.mpr (by rintro _ ⟨f,hf,_⟩; exact hk f hf)).symm
  let ha := bend_actual hS hd i σ _ (mem_range_self e)
  refine ⟨.chart (A.cut measurable_id ha),_,A.seed measurable_id ha id (fun _ => rfl),
    mem_range_self e,?_⟩
  exact (T.codes_orbit e).trans (congrArg T.codes he)

end ReturnTypes

end Fixed
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
