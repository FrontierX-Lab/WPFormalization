import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPPlainFinite

/-! Recover stable curves from their smooth unmarked parts up to the finite gluing choices. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable

open ComplexEtale WP.Topology
local notation "k₀" => Spec (CommRingCat.of ℂ)
local notation "o" => IsLocalRing.closedPoint ℂ
variable {g n : ℕ}

def Splittable (C : Physical.Object g n) :=
  ∃ (m : ℕ) (A : PlainSplit C m), A.Presents C A.original

theorem countable_of_split (C : Physical.Object g n)
    (h : ∀ Z : Physical.Object g n, Splittable Z) :
    ∃ S : Set (Physical.Object g n), S.Countable ∧
      ∀ D, SamePlain C D → ∃ Z ∈ S, Nonempty (D ⟶ Z) := by
  obtain ⟨k,R,_⟩ := h C
  choose S hS hh using fun (m : ℕ) (p : PlainSplit.Shape k m) => R.fixed_shape p
  refine ⟨⋃ m, ⋃ p, S m p,Set.countable_iUnion (fun m => ?_),?_⟩
  · have : Countable (PlainSplit.Shape k m) := by unfold PlainSplit.Shape; infer_instance
    exact Set.countable_iUnion fun p => (hS m p).countable
  rintro D ⟨e,he,hf⟩
  obtain ⟨m,A,hA⟩ := h D
  obtain ⟨Z,hZ,hu⟩ := hh m (R.shape A e) D ⟨A,e,he,hf,rfl,hA⟩
  exact ⟨Z,Set.mem_iUnion.mpr ⟨m,Set.mem_iUnion.mpr ⟨_,hZ⟩⟩,hu⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable
