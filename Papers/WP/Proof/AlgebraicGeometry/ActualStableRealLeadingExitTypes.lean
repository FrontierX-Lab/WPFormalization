import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingReturnTypes

/-! Edge representatives are classified by their labelled destination. -/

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

abbrev Other (L : List ℝ) := ↥(Finset.range L.length)

structure BoundaryList (S : Fixed) (i : Fin S.n) (L : List ℝ) where
  get : Other L ≃ {j : Fin S.n // j ≠ i}
  length_eq : ∀ j, S.L (get j).val = L[j.val]!

structure ExitTypes {L : List ℝ} (B : BoundaryList S i L) where
  transitive : ∀ e f : (D).Edge, (D).destination e = (D).destination f →
    ∃ u : S.G, u • (D).edgeCode e = (D).edgeCode f
  places : ∀ j, ∃ e, (D).destination e = (B.get j).val ∧
    Nonempty (Placement S ray (exterior S.g j.val L) ((D).edgeCode e) Prod.snd)

namespace ExitTypes

variable {hS hd i σ} {L : List ℝ} {B : BoundaryList S i L}
  (T : ExitTypes hS hd i σ B)

def codes (B : BoundaryList S i L) (j : Other L) : Set S.Words :=
  {p | ∃ e, (D).destination e = (B.get j).val ∧ (D).edgeCode e = p}

theorem codes_disjoint {j k : Other L} {p : S.Words}
    (h : p ∈ @codes S hS hd i σ L B j) (h' : p ∈ @codes S hS hd i σ L B k) : j = k := by
  obtain ⟨e,he,rfl⟩ := h
  obtain ⟨f,hf,h⟩ := h'
  rw [(D).edgeCode_injective h,he] at hf
  exact B.get.injective (Subtype.ext hf)

include T in
theorem codes_orbit (j : Other L) (e : (D).Edge) (he : (D).destination e = (B.get j).val) :
    MulAction.orbit S.G ((D).edgeCode e) = @codes S hS hd i σ L B j := by
  ext p
  constructor
  · intro hp
    obtain ⟨f,hf⟩ := edge_orbit hS hd i σ (mem_range_self e) hp
    have h₁ : p ∈ MulAction.orbit S.G ((D).edgeCode f) := ⟨1,by simpa only [one_smul] using hf⟩
    exact ⟨f,(edge_orbits_apart hS hd i σ e f p hp h₁).symm.trans he,hf⟩
  rintro ⟨f,hf,rfl⟩
  exact T.transitive e f (he.trans hf.symm)

include T in
theorem assigned (j : Other L) : ∃ (A : Occupation S ray (exterior S.g j.val L)) (w : S.Words),
    A.Seed w (fun t => (L[j.val]!,t)) ∧ A.represented w (range (D).edgeCode) ∧
      A.members w = @codes S hS hd i σ L B j := by
  obtain ⟨e,he,⟨A⟩⟩ := T.places j
  let ha := edge_actual hS hd i σ e
  refine ⟨.chart (A.cut measurable_snd ha),_,A.seed measurable_snd ha _ ?_,
    mem_range_self e,T.codes_orbit j e he⟩
  intro y
  apply Prod.ext
  · exact ((edge_fst hS hd i σ e y).trans ((congrArg S.L he).trans (B.length_eq j))).symm
  rfl

end ExitTypes

end Fixed
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
