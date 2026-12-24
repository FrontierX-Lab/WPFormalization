import Papers.WP.Proof.Local.TwoCarrierTypedPhysicalEdges.Ranks
import Papers.WP.Proof.Local.TwoRootKernelLimit.Physical

/-! Exact complete physical-rank summation, without multiplying a joint
pattern by the number of admissible original r values. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace WP.V5.Stage1.PairTypedEdges
open WP.V5.Stage1.PairFixedTypes
open WP.External WP.V5.Local WP.V5.Local.TupleIntegral WP.V5.RawFibre WP.V5.GenuineChildCut
open WP.V5.SourceSlotRealization WP.V5.CutEdgeReindex WP.V5.Stage1.TwoRootSkeleton
open WP.V5.Stage1.JointPositiveKernel WP.V5.Stage1.PairKernelUpper WP.V5.Stage1.PairKernelFold
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P} (F : FibreFamily G)

/-- Each independent joint pattern/allocation occurs at exactly ONE
original physical edge rank. Both infinite allocation sums are genuine
ENNReal sums; no finite array cardinal bound is used. -/
theorem typed_exterior_edge_rank_allocation_sum (g M n B : ℕ) {k1 k2 : ℕ} (tg ta:Fin 2→ℕ)
    (W R S : ℝ) (hR : 0≤R) (hS : 0≤S) (j k : ℕ) (hj : 0<j) (hk : 0<k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k) :
    (∑r∈Finset.range (B+1),(r.factorial : ℝ≥0∞)⁻¹*
      ∑p : SlotPattern (k1+k2),
        ∑'a : (Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
          ∑e : Fin r≃Fin (Fintype.card (SlotPattern.Edge p)),
            ∫⁻x : PositiveLengths r,
              (if Matches ((twoRootSkeleton p e).cutData a.1 a.2) (selectedRoots p) tg ta then
                admissiblePositiveKernel F g M p a e x R S hR hS j k hj hk f q else 0)*
                ∏i,ENNReal.ofReal (x.val i)
                  ∂positiveLengthMeasure.restrict (physicalBox r W))=
      ∑p : SlotPattern (k1+k2),
        ∑'a : (Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
          if Fintype.card (SlotPattern.Edge p)≤B then
            (∫⁻x : PositiveLengths (Fintype.card (SlotPattern.Edge p)),
              (if Matches ((twoRootSkeleton p (Equiv.refl _)).cutData a.1 a.2) (selectedRoots p) tg ta then
                admissiblePositiveKernel F g M p a (Equiv.refl _) x R S hR hS j k hj hk f q else 0)*
                ∏i,ENNReal.ofReal (x.val i)
                  ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card (SlotPattern.Edge p)) W)) else 0:=by
  calc
    _=∑r∈Finset.range (B+1),∑p : SlotPattern (k1+k2),
        ∑'a : (Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
          (r.factorial : ℝ≥0∞)⁻¹*
            ∑e : Fin r≃Fin (Fintype.card (SlotPattern.Edge p)),
              ∫⁻x : PositiveLengths r,
                (if Matches ((twoRootSkeleton p e).cutData a.1 a.2) (selectedRoots p) tg ta then
                admissiblePositiveKernel F g M p a e x R S hR hS j k hj hk f q else 0)*
                  ∏i,ENNReal.ofReal (x.val i)
                    ∂positiveLengthMeasure.restrict (physicalBox r W):=by
      apply Finset.sum_congr rfl
      intro r _hr
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _hp
      exact ENNReal.tsum_mul_left.symm
    _=∑p : SlotPattern (k1+k2),∑r∈Finset.range (B+1),
        ∑'a : (Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
          (r.factorial : ℝ≥0∞)⁻¹*
            ∑e : Fin r≃Fin (Fintype.card (SlotPattern.Edge p)),
              ∫⁻x : PositiveLengths r,
                (if Matches ((twoRootSkeleton p e).cutData a.1 a.2) (selectedRoots p) tg ta then
                admissiblePositiveKernel F g M p a e x R S hR hS j k hj hk f q else 0)*
                  ∏i,ENNReal.ofReal (x.val i)
                    ∂positiveLengthMeasure.restrict (physicalBox r W):=by
      rw [Finset.sum_comm]
    _=∑p : SlotPattern (k1+k2),
        ∑'a : (Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
          ∑r∈Finset.range (B+1),(r.factorial : ℝ≥0∞)⁻¹*
            ∑e : Fin r≃Fin (Fintype.card (SlotPattern.Edge p)),
              ∫⁻x : PositiveLengths r,
                (if Matches ((twoRootSkeleton p e).cutData a.1 a.2) (selectedRoots p) tg ta then
                admissiblePositiveKernel F g M p a e x R S hR hS j k hj hk f q else 0)*
                  ∏i,ENNReal.ofReal (x.val i)
                    ∂positiveLengthMeasure.restrict (physicalBox r W):=by
      apply Finset.sum_congr rfl
      intro p _hp
      exact (Summable.tsum_finsetSum (L:=.unconditional _) (fun _ _=>ENNReal.summable)).symm
    _=_:=by
      apply Finset.sum_congr rfl
      intro p _hp
      apply tsum_congr
      intro a
      simpa only [exterior_matches] using typed_exterior_edge_rank_sum F g M B p a tg ta W R S hR hS j k hj hk f q

/-- ALL original ranks/r! reduce to the unboxed canonical joint-kernel
integrals with coefficient exactly one. Oversize nominal patterns have
zero actual admissible weight, proved from the true original caps. -/
theorem typed_exterior_bounded_rank_integrals (g M n : ℕ) {k1 k2 : ℕ} (tg ta:Fin 2→ℕ)
    (W R S : ℝ) (hR : 0≤R) (hS : 0≤S) (j k : ℕ) (hj : 0<j) (hk : 0<k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k) :
    (∑r∈Finset.range (2*(M+2)+1),(r.factorial : ℝ≥0∞)⁻¹*
      ∑p : SlotPattern (k1+k2),
        ∑'a : (Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
          ∑e : Fin r≃Fin (Fintype.card (SlotPattern.Edge p)),
            ∫⁻x : PositiveLengths r,
              (if Matches ((twoRootSkeleton p e).cutData a.1 a.2) (selectedRoots p) tg ta then
                admissiblePositiveKernel F g M p a e x R S hR hS j k hj hk f q else 0)*
                ∏i,ENNReal.ofReal (x.val i)
                  ∂positiveLengthMeasure.restrict (physicalBox r W))=
      ∑p : SlotPattern (k1+k2),
        ∑'a : (Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
          ∫⁻x : PositiveLengths (Fintype.card (SlotPattern.Edge p)),
            (if Matches ((twoRootSkeleton p (Equiv.refl _)).cutData a.1 a.2) (selectedRoots p) tg ta then
                admissiblePositiveKernel F g M p a (Equiv.refl _) x R S hR hS j k hj hk f q else 0)*
              ∏i,ENNReal.ofReal (x.val i)
                ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card (SlotPattern.Edge p)) W):=by
  rw [typed_exterior_edge_rank_allocation_sum]
  apply Finset.sum_congr rfl
  intro p _hp
  apply tsum_congr
  intro a
  by_cases he : Fintype.card (SlotPattern.Edge p)≤2*(M+2)
  · exact ite_eq_left he
  · have hr : 2*(M+2)<Fintype.card (SlotPattern.Edge p):=Nat.lt_of_not_ge he
    rw [ite_eq_right he]
    symm
    have hz (x : PositiveLengths (Fintype.card (SlotPattern.Edge p))) :=
      WP.V5.Stage1.PairKernelLimit.admissible_kernel_zero_of_large_edge_count F g M p a (Equiv.refl _) hr x
        R S hR hS j k hj hk f q
    simp only [hz,ite_self,zero_mul,lintegral_zero]

end WP.V5.Stage1.PairTypedEdges
