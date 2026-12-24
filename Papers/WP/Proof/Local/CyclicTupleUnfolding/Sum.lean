import Papers.WP.Proof.Local.CyclicTupleUnfolding.Cosets
import Papers.WP.Proof.Local.TupleTransport.Sum

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped UpperHalfPlane Classical ENNReal
namespace WP.V5.Stage1.CyclicUnfold
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.RootClosed
open WP.V5.Local.CosetUnfolding WP.V5.Local.FixedTuple WP.V5.Local.TupleTransport

/-- Exact one-coset reindex of ALL intrinsic primitive ordered tuples.
Root closure is discharged for the actual primitive cyclic subgroup. -/
theorem cyclic_one_coset_tuple_sum (Gamma : SurfaceGroup) (c : Deck Gamma)
    (hc : NativePrimitive Gamma c) (R : ℝ) (j : ℕ) (hj : 0<j)
    (g : Deck Gamma) (x : PSL2) (f : (Fin j → PSL2) → ℝ≥0∞) :
    tupleSum (subgroupSurface Gamma (Subgroup.zpowers c)) R j univ f ((g : PSL2)⁻¹*x)=
      ∑' a : {a : PrimitiveDeckTuple Gamma j // ∀ i,
        (g : PSL2)⁻¹*(a.val i : PSL2)*(g : PSL2)∈subgroupPSL Gamma (Subgroup.zpowers c)},
        if a.val∈cyclicOrbitTupleSubset Gamma c j then
          (windowFrames Gamma R j a.val).indicator (fun y => f (readTuple Gamma j y a.val)) x else 0 := by
  rw [tupleSum_conjugated_subgroup Gamma (Subgroup.zpowers c)
    (primitive_zpowers_root_closed Gamma c hc) R j g x univ f]
  apply tsum_congr
  intro a
  have ha : a.val∈cyclicOrbitTupleSubset Gamma c j :=
    (cyclicOrbitTupleSubset_mem_iff Gamma c hj a.val).mpr ⟨g,a.property⟩
  simp only [Set.mem_univ,ha,ite_true]

/-- The exact cyclic analogue of the spatial physical-support reindex.
EVERY tuple is counted once by its proved common cyclic coset. Both inverse
orientations stay inside the intrinsic primitive catalogue. -/
theorem cyclic_orbit_tuple_coset_sum (Gamma : SurfaceGroup) (c : Deck Gamma)
    (hc : NativePrimitive Gamma c) (R : ℝ) (j : ℕ) (hj : 0<j)
    (x : PSL2) (f : (Fin j → PSL2) → ℝ≥0∞) :
    tupleSum Gamma R j (cyclicOrbitTupleSubset Gamma c j) f x=
      ∑' q : Deck Gamma ⧸ Subgroup.zpowers c,
        tupleSum (subgroupSurface Gamma (Subgroup.zpowers c)) R j univ f ((q.out : PSL2)⁻¹*x) := by
  let H := Subgroup.zpowers c
  let S := cyclicOrbitTupleSubset Gamma c j
  let M (q : Deck Gamma ⧸ H) : Set (PrimitiveDeckTuple Gamma j) :=
    {a | ∀ i, (q.out : PSL2)⁻¹*(a.val i : PSL2)*(q.out : PSL2)∈subgroupPSL Gamma H}
  let F (a : PrimitiveDeckTuple Gamma j) : ℝ≥0∞ :=
    if a∈S then (windowFrames Gamma R j a).indicator (fun y => f (readTuple Gamma j y a)) x else 0
  symm
  calc
    _ = ∑' q : Deck Gamma ⧸ H, ∑' a : PrimitiveDeckTuple Gamma j, (M q).indicator F a := by
      apply tsum_congr
      intro q
      rw [cyclic_one_coset_tuple_sum Gamma c hc R j hj q.out x f]
      exact tsum_subtype (M q) F
    _ = ∑' a : PrimitiveDeckTuple Gamma j, ∑' q : Deck Gamma ⧸ H, (M q).indicator F a :=
      ENNReal.tsum_comm
    _ = ∑' a : PrimitiveDeckTuple Gamma j, F a := by
      apply tsum_congr
      intro a
      by_cases ha : a∈S
      · obtain ⟨q0,hq0,hUnique⟩ := cyclic_tuple_coset_exists_unique Gamma c hc hj a ha
        have hz (q : Deck Gamma ⧸ H) (hq : q≠q0) : (M q).indicator F a=0 := by
          apply Set.indicator_of_notMem
          intro hm
          exact hq (hUnique q hm)
        rw [tsum_eq_single q0 hz]
        exact Set.indicator_of_mem (show a∈M q0 from hq0) F
      · have hz : F a=0 := by simp [F,ha]
        simp only [Set.indicator_apply,hz,ite_self,tsum_zero]
    _ = _ := rfl

end WP.V5.Stage1.CyclicUnfold
