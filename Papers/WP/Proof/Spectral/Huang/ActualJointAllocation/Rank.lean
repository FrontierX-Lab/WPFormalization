import Papers.WP.Proof.Spectral.Huang.ActualJointAllocation.Finite

/-! ALL original labelled cusp and exterior genus allocations are the
existing full jointKernel. Only the actual fixed AH root averages factor
out. This supplies the literal numerical dictionary needed by S2. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal
namespace WP.V5.AHJointAllocation
open WP.External WP.Critical WP.External.HyperbolicPacking WP.V5.Spectral
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.CutSlot WP.V5.GenuineChildCut WP.V5.OrbitalVolume
open WP.V5.SourceSlotRealization WP.V5.Stage1.TwoRootSkeleton WP.V5.CutEdgeReindex
open WP.V5.Stage1.PositivePairSource WP.V5.Stage1.PairSourceWeight WP.V5.Stage1.PairKernelFold
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.SkeletonSeries WP.V5.AHJointKernel
variable {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
  {hc:CompleteAmbient A} {SB:SourceBundle A hc} (W0:ClassicalWPSource SB)
  (Slices:ClassicalBorderedSlices W0) (M:HuangBorderedModuliFamily.{u,v,w} G)
  (N:NativeBorderedFamilySource Slices M)

open WP.V5.Stage1.JointPositiveKernel
include W0 Slices N in
/-- Each independent joint pattern/allocation occurs at exactly ONE
original physical edge rank. Both infinite allocation sums are genuine
ENNReal sums; no finite array cardinal bound is used. -/
theorem original_orbital_rank_allocation_sum (g m n b : ℕ) {k1 k2 : ℕ}
    (W R S B C:ℝ) (f q:ℝ→ℝ) (hf:HuangTest f R B) (hq:HuangTest q S C) :
    (∑r∈Finset.range (b+1),(r.factorial : ℝ≥0∞)⁻¹*
      ∑p : SlotPattern (k1+k2),
        ∑'a : (Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
          ∑e : Fin r≃Fin (Fintype.card (SlotPattern.Edge p)),
            ∫⁻x : PositiveLengths r,
              admissibleOrbitalKernel M g m p a e x f q R S*
                ∏i,ENNReal.ofReal (x.val i)
                  ∂positiveLengthMeasure.restrict (physicalBox r W))=
      ∑p : SlotPattern (k1+k2),
        ∑'a : (Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
          if Fintype.card (SlotPattern.Edge p)≤b then
            (∫⁻x : PositiveLengths (Fintype.card (SlotPattern.Edge p)),
              admissibleOrbitalKernel M g m p a (Equiv.refl _) x f q R S*
                ∏i,ENNReal.ofReal (x.val i)
                  ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card (SlotPattern.Edge p)) W)) else 0:=by
  calc
    _=∑r∈Finset.range (b+1),∑p : SlotPattern (k1+k2),
        ∑'a : (Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
          (r.factorial : ℝ≥0∞)⁻¹*
            ∑e : Fin r≃Fin (Fintype.card (SlotPattern.Edge p)),
              ∫⁻x : PositiveLengths r,
                admissibleOrbitalKernel M g m p a e x f q R S*
                  ∏i,ENNReal.ofReal (x.val i)
                    ∂positiveLengthMeasure.restrict (physicalBox r W):=by
      apply Finset.sum_congr rfl
      intro r _hr
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _hp
      exact ENNReal.tsum_mul_left.symm
    _=∑p : SlotPattern (k1+k2),∑r∈Finset.range (b+1),
        ∑'a : (Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
          (r.factorial : ℝ≥0∞)⁻¹*
            ∑e : Fin r≃Fin (Fintype.card (SlotPattern.Edge p)),
              ∫⁻x : PositiveLengths r,
                admissibleOrbitalKernel M g m p a e x f q R S*
                  ∏i,ENNReal.ofReal (x.val i)
                    ∂positiveLengthMeasure.restrict (physicalBox r W):=by
      rw [Finset.sum_comm]
    _=∑p : SlotPattern (k1+k2),
        ∑'a : (Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
          ∑r∈Finset.range (b+1),(r.factorial : ℝ≥0∞)⁻¹*
            ∑e : Fin r≃Fin (Fintype.card (SlotPattern.Edge p)),
              ∫⁻x : PositiveLengths r,
                admissibleOrbitalKernel M g m p a e x f q R S*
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
      exact orbital_kernel_edge_rank_sum W0 Slices M N g m b p a W f q R S B C hf hq

/-- A nonzero independent actual code obeys the ORIGINAL physical-edge
bound from its two genuine root caps and true halfside coverage. -/
theorem orbital_kernel_zero_of_large_edge_count (g m : ℕ) {n r k1 k2 : ℕ}
    (p : SlotPattern (k1+k2))
    (a : (Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)))
    (e : Fin r≃Fin (Fintype.card (SlotPattern.Edge p))) (hr : 2*(m+2)<r)
    (x:PositiveLengths r) (f q:ℝ→ℝ) (R S:ℝ) :
    admissibleOrbitalKernel M g m p a e x f q R S=0:=by
  by_contra hnz
  let E:=(twoRootSkeleton p e).cutData a.1 a.2
  have had : ((∑v,a.1 v)+r+1=g+(Fintype.card (Vertex p)+1)) ∧
      (∀i : Fin 2,2*a.1 (selectedRoots p i)+E.boundaryCount (selectedRoots p i)≤ m+2) ∧
      (twoRootSkeleton p e).Connected:=by
    by_contra hn
    apply hnz
    dsimp only [E] at hn
    simp only [admissibleOrbitalKernel,ite_eq_right hn]
  have he : WP.V5.Stage1.PairCutCover.Eligible E m (selectedRoots p):=
    ⟨selectedRoots_injective p,had.2.1,independent_two_root_edge_cover p e⟩
  have hb:=WP.V5.Stage1.PairCutCover.eligible_edge_bound E (selectedRoots p) he
  omega

include W0 Slices N in
/-- ALL original ranks/r! reduce to the unboxed canonical joint-kernel
integrals with coefficient exactly one. Oversize nominal patterns have
zero actual admissible weight, proved from the true original caps. -/
theorem original_orbital_bounded_rank_integrals (g m n : ℕ) {k1 k2 : ℕ}
    (W R S B C:ℝ) (f q:ℝ→ℝ) (hf:HuangTest f R B) (hq:HuangTest q S C) :
    (∑r∈Finset.range (2*(m+2)+1),(r.factorial : ℝ≥0∞)⁻¹*
      ∑p : SlotPattern (k1+k2),
        ∑'a : (Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
          ∑e : Fin r≃Fin (Fintype.card (SlotPattern.Edge p)),
            ∫⁻x : PositiveLengths r,
              admissibleOrbitalKernel M g m p a e x f q R S*
                ∏i,ENNReal.ofReal (x.val i)
                  ∂positiveLengthMeasure.restrict (physicalBox r W))=
      ∑p : SlotPattern (k1+k2),
        ∑'a : (Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
          ∫⁻x : PositiveLengths (Fintype.card (SlotPattern.Edge p)),
            admissibleOrbitalKernel M g m p a (Equiv.refl _) x f q R S*
              ∏i,ENNReal.ofReal (x.val i)
                ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card (SlotPattern.Edge p)) W):=by
  rw [original_orbital_rank_allocation_sum W0 Slices M N g m n (2*(m+2)) W R S B C f q hf hq]
  apply Finset.sum_congr rfl
  intro p _hp
  apply tsum_congr
  intro a
  by_cases he : Fintype.card (SlotPattern.Edge p)≤2*(m+2)
  · exact ite_eq_left he
  · have hr : 2*(m+2)<Fintype.card (SlotPattern.Edge p):=Nat.lt_of_not_ge he
    rw [ite_eq_right he]
    symm
    have hz (x : PositiveLengths (Fintype.card (SlotPattern.Edge p))) :=
      orbital_kernel_zero_of_large_edge_count M g m p a (Equiv.refl _) hr x
        f q R S
    simp only [hz,zero_mul,lintegral_zero]


end WP.V5.AHJointAllocation
