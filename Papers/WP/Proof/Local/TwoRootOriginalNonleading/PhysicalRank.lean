import Papers.WP.Proof.Local.TwoRootOriginalNonleading.Integrated

/-! Exact complete physical-rank summation, without multiplying a joint
pattern by the number of admissible original r values. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace WP.V5.Stage1.PairKernelLimit
open WP.External WP.V5.Local WP.V5.Local.TupleIntegral WP.V5.RawFibre WP.V5.GenuineChildCut
open WP.V5.SourceSlotRealization WP.V5.CutEdgeReindex WP.V5.Stage1.TwoRootSkeleton
open WP.V5.Stage1.JointPositiveKernel WP.V5.Stage1.PairKernelUpper
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P} (F : FibreFamily G)

/-- The original r! and ALL actual edge counts cancel exactly once for
one joint pattern/allocation. No multiple-rank upper estimate is substituted. -/
theorem nonleading_kernel_edge_rank_sum (F : FibreFamily G)
    (g M B : ℕ) {n k1 k2 : ℕ} (p : SlotPattern (k1+k2))
    (a : (Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)))
    (W R S : ℝ) (hR : 0≤R) (hS : 0≤S) (j k : ℕ) (hj : 0<j) (hk : 0<k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k) :
    (∑r∈Finset.range (B+1),(r.factorial : ℝ≥0∞)⁻¹*
      (∑e : Fin r≃Fin (Fintype.card (SlotPattern.Edge p)),
        ∫⁻x : PositiveLengths r,nonleadingAllocationKernel F g M p a e x R S hR hS j k hj hk f q*
          ∏i,ENNReal.ofReal (x.val i)
          ∂positiveLengthMeasure.restrict (physicalBox r W)))=
      if Fintype.card (SlotPattern.Edge p)≤B then
        (∫⁻y : PositiveLengths (Fintype.card (SlotPattern.Edge p)),
          nonleadingAllocationKernel F g M p a (Equiv.refl _) y R S hR hS j k hj hk f q*
            ∏i,ENNReal.ofReal (y.val i)
            ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card (SlotPattern.Edge p)) W)) else 0:=by
  calc
    _=(∑r∈Finset.range (B+1),(r.factorial : ℝ≥0∞)⁻¹*
        (∑e : Fin r≃Fin (Fintype.card (SlotPattern.Edge p)),
          ∫⁻x : PositiveLengths r,
            nonleadingAllocationKernel F g M p a (Equiv.refl _) (positiveLengthEquiv e.symm x)
              R S hR hS j k hj hk f q * ∏i,ENNReal.ofReal (x.val i)
              ∂positiveLengthMeasure.restrict (physicalBox r W))):=by
      apply Finset.sum_congr rfl
      intro r _hr
      congr 1
      apply Finset.sum_congr rfl
      intro e _he
      apply lintegral_congr_ae
      filter_upwards [] with x
      exact congrArg (fun v : ℝ≥0∞=>v*∏i,ENNReal.ofReal (x.val i))
        (nonleading_kernel_physical_reindex F g M p a e x R S hR hS j k hj hk f q)
    _=_:=physical_edge_rank_sum B (Fintype.card (SlotPattern.Edge p)) W
      (fun y=>nonleadingAllocationKernel F g M p a (Equiv.refl _) y R S hR hS j k hj hk f q)

/-- Each independent joint pattern/allocation occurs at exactly ONE
original physical edge rank. Both infinite allocation sums are genuine
ENNReal sums; no finite array cardinal bound is used. -/
theorem original_nonleading_edge_rank_allocation_sum (g M n B : ℕ) {k1 k2 : ℕ}
    (W R S : ℝ) (hR : 0≤R) (hS : 0≤S) (j k : ℕ) (hj : 0<j) (hk : 0<k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k) :
    (∑r∈Finset.range (B+1),(r.factorial : ℝ≥0∞)⁻¹*
      ∑p : SlotPattern (k1+k2),
        ∑'a : (Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
          ∑e : Fin r≃Fin (Fintype.card (SlotPattern.Edge p)),
            ∫⁻x : PositiveLengths r,
              nonleadingAllocationKernel F g M p a e x R S hR hS j k hj hk f q*
                ∏i,ENNReal.ofReal (x.val i)
                  ∂positiveLengthMeasure.restrict (physicalBox r W))=
      ∑p : SlotPattern (k1+k2),
        ∑'a : (Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
          if Fintype.card (SlotPattern.Edge p)≤B then
            (∫⁻x : PositiveLengths (Fintype.card (SlotPattern.Edge p)),
              nonleadingAllocationKernel F g M p a (Equiv.refl _) x R S hR hS j k hj hk f q*
                ∏i,ENNReal.ofReal (x.val i)
                  ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card (SlotPattern.Edge p)) W)) else 0:=by
  calc
    _=∑r∈Finset.range (B+1),∑p : SlotPattern (k1+k2),
        ∑'a : (Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
          (r.factorial : ℝ≥0∞)⁻¹*
            ∑e : Fin r≃Fin (Fintype.card (SlotPattern.Edge p)),
              ∫⁻x : PositiveLengths r,
                nonleadingAllocationKernel F g M p a e x R S hR hS j k hj hk f q*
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
                nonleadingAllocationKernel F g M p a e x R S hR hS j k hj hk f q*
                  ∏i,ENNReal.ofReal (x.val i)
                    ∂positiveLengthMeasure.restrict (physicalBox r W):=by
      rw [Finset.sum_comm]
    _=∑p : SlotPattern (k1+k2),
        ∑'a : (Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
          ∑r∈Finset.range (B+1),(r.factorial : ℝ≥0∞)⁻¹*
            ∑e : Fin r≃Fin (Fintype.card (SlotPattern.Edge p)),
              ∫⁻x : PositiveLengths r,
                nonleadingAllocationKernel F g M p a e x R S hR hS j k hj hk f q*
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
      exact nonleading_kernel_edge_rank_sum F g M B p a W R S hR hS j k hj hk f q

/-- ALL original ranks/r! reduce to the unboxed canonical joint-kernel
integrals with coefficient exactly one. Oversize nominal patterns have
zero actual admissible weight, proved from the true original caps. -/
theorem original_nonleading_bounded_rank_integrals (g M n : ℕ) {k1 k2 : ℕ}
    (W R S : ℝ) (hR : 0≤R) (hS : 0≤S) (j k : ℕ) (hj : 0<j) (hk : 0<k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k) :
    (∑r∈Finset.range (2*(M+2)+1),(r.factorial : ℝ≥0∞)⁻¹*
      ∑p : SlotPattern (k1+k2),
        ∑'a : (Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
          ∑e : Fin r≃Fin (Fintype.card (SlotPattern.Edge p)),
            ∫⁻x : PositiveLengths r,
              nonleadingAllocationKernel F g M p a e x R S hR hS j k hj hk f q*
                ∏i,ENNReal.ofReal (x.val i)
                  ∂positiveLengthMeasure.restrict (physicalBox r W))=
      ∑p : SlotPattern (k1+k2),
        ∑'a : (Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
          ∫⁻x : PositiveLengths (Fintype.card (SlotPattern.Edge p)),
            nonleadingAllocationKernel F g M p a (Equiv.refl _) x R S hR hS j k hj hk f q*
              ∏i,ENNReal.ofReal (x.val i)
                ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card (SlotPattern.Edge p)) W):=by
  rw [original_nonleading_edge_rank_allocation_sum]
  apply Finset.sum_congr rfl
  intro p _hp
  apply tsum_congr
  intro a
  by_cases he : Fintype.card (SlotPattern.Edge p)≤2*(M+2)
  · exact ite_eq_left he
  · have hr : 2*(M+2)<Fintype.card (SlotPattern.Edge p):=Nat.lt_of_not_ge he
    rw [ite_eq_right he]
    symm
    have hz (x : PositiveLengths (Fintype.card (SlotPattern.Edge p))) :
        nonleadingAllocationKernel F g M p a (Equiv.refl _) x R S hR hS j k hj hk f q = 0 := by
      have ha := admissible_kernel_zero_of_large_edge_count F g M p a (Equiv.refl _) hr x
        R S hR hS j k hj hk f q
      simp [nonleadingAllocationKernel, ha]
    simp only [hz, zero_mul, lintegral_zero]

end WP.V5.Stage1.PairKernelLimit
