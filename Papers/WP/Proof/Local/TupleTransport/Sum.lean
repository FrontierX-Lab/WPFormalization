import Papers.WP.Proof.Local.TupleTransport.Conjugate

noncomputable section
set_option autoImplicit false
open Set
open scoped Classical ENNReal
namespace WP.V5.Local.TupleTransport
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.CosetUnfolding WP.V5.Local.FixedTuple

/-- EXACT one-coset count reindexing on actual primitive ordered tuples and
the unchanged physical window/frame test. Generic S is an index restriction;
this lemma alone is not the physical-support or outer-carrier identity. -/
theorem tupleSum_conjugated_subgroup (Gamma : SurfaceGroup) (H : Subgroup (Deck Gamma))
    (hRoot : ∀ b : Deck Gamma, ∀ m : ℕ, 0 < m → b^m ∈ H → b ∈ H)
    (R : ℝ) (j : ℕ) (g : Deck Gamma) (x : PSL2)
    (S : Set (PrimitiveDeckTuple (subgroupSurface Gamma H) j))
    (f : (Fin j → PSL2) → ℝ≥0∞) :
    tupleSum (subgroupSurface Gamma H) R j S f ((g : PSL2)⁻¹*x)=
      ∑' a : {a : PrimitiveDeckTuple Gamma j //
        ∀ i, (g : PSL2)⁻¹*(a.val i : PSL2)*(g : PSL2) ∈ subgroupPSL Gamma H},
        if (conjugatedSubgroupTupleEquiv Gamma H hRoot j g).symm a ∈ S then
          (windowFrames Gamma R j a.val).indicator (fun y => f (readTuple Gamma j y a.val)) x else 0 := by
  rw [tupleSum,←(conjugatedSubgroupTupleEquiv Gamma H hRoot j g).tsum_eq]
  apply tsum_congr
  intro a
  rw [Equiv.symm_apply_apply]
  by_cases ha : a ∈ S
  · simp only [ha,ite_true,Set.indicator_apply]
    rw [window_conjugatedSubgroupTuple]
    rw [read_conjugatedSubgroupTuple]
  · simp only [ha,ite_false]

end WP.V5.Local.TupleTransport
