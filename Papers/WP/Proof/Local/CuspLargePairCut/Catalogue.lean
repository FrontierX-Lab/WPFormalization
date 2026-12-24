import Papers.WP.Proof.Local.CuspLargePairCut.Domination
import Papers.WP.Proof.Local.CuspLargePairCut.Domination
import Papers.WP.Proof.Local.TwoRootPooledCodes.Catalogue
import Papers.WP.Proof.Local.TwoRootKernelUpper.Observable

/-! Once-only original numerical cut catalogue, with arbitrary actual AH
weights. Exact matching-index normalization supplies coefficient ONE. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal
namespace WP.V5.CuspPairCut
open WP.V5.AHJointKernel
open WP.External WP.Critical WP.External.HyperbolicPacking WP.V5.Spectral
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.CutSlot WP.V5.GenuineChildCut WP.V5.OrbitalVolume
open WP.V5.SourceSlotRealization WP.V5.Stage1.TwoRootSkeleton
open WP.V5.Stage1.JointMatching WP.V5.Stage1.PooledPair
open WP.V5.Stage1.JointPositiveKernel WP.V5.Stage1.PairRigidity

/-- The third vertex is forced by the actual Euler/caps, so the full
unrooted orientation index applies to both ordered roots. -/
theorem orbital_kernel_nonzero_three_vertices_cusp
    {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    (M:HuangBorderedModuliFamily.{u,v,w} G) {n:ℕ} (g m:ℕ) (hCusp:2*(m+2)<n)
    {r k1 k2:ℕ} (p:SlotPattern (k1+k2))
    (a:(Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)))
    (e:Fin r≃Fin (Fintype.card (SlotPattern.Edge p))) (x:PositiveLengths r)
    (f q:ℝ→ℝ) (T S:ℝ) (hnz:admissibleOrbitalKernel M g m p a e x f q T S≠0):
    3≤Fintype.card (Vertex p)+1:=by
  let E:=(twoRootSkeleton p e).cutData a.1 a.2
  have hAd:((∑v,a.1 v)+r+1=g+(Fintype.card (Vertex p)+1)) ∧
      (∀i:Fin 2,2*a.1 (selectedRoots p i)+E.boundaryCount (selectedRoots p i)≤ m+2) ∧
      (twoRootSkeleton p e).Connected:=by
    by_contra h
    dsimp only [E] at h
    exact hnz (by simp only [admissibleOrbitalKernel,ite_eq_right h])
  have he:WP.V5.Stage1.PairCutCover.Eligible E m (selectedRoots p):=
    ⟨selectedRoots_injective p,hAd.2.1,independent_two_root_edge_cover p e⟩
  exact eligible_pair_components_ge_three_cusp E (selectedRoots p) he hCusp

variable {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
  {hc:CompleteAmbient A} {SB:SourceBundle A hc} (W0:ClassicalWPSource SB)
  (Slices:ClassicalBorderedSlices W0) (M:HuangBorderedModuliFamily.{u,v,w} G)
  (N:NativeBorderedFamilySource Slices M)

include W0 Slices N in
/-- Actual AH fixed-degree catalogue to all original allocations, with
ONE full orientation index and the two separate slot factorials. -/
theorem fixed_degree_catalogue_weight_le_cusp
    (Top:MulticurveTopology.{u,v,w,z} G H) (g n r m:ℕ) (hCusp:2*(m+2)<n)
    (k1 k2:ℕ) (x:PositiveLengths r) (f q:ℝ→ℝ) (T S B C:ℝ)
    (hf:HuangTest f T B) (hq:HuangTest q S C):
    (∑o:Top.Orbit g n r,Top.coefficient o*
      ∑roots:Fin 2→Fin (Top.cut o).components,
        if WP.V5.Stage1.PairCutCover.Eligible (Top.cut o) m roots ∧
            Fintype.card (CarrierSide (Top.cut o) (roots 0))=k1 ∧
            Fintype.card (CarrierSide (Top.cut o) (roots 1))=k2 then
          ENNReal.ofReal ((Top.cut o).volumeProduct G x.val*
            rootAverage M (Top.cut o) (Top.cut_stable o) (roots 0) x f T*
            rootAverage M (Top.cut o) (Top.cut_stable o) (roots 1) x q S) else 0)≤
    ((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹*
      ∑'p:SlotPattern (k1+k2),
        ∑'a:(Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
          ∑'e:Fin r≃Fin (Fintype.card (SlotPattern.Edge p)),
            admissibleOrbitalKernel M g m p a e x f q T S:=by
  calc
    _≤∑o:Top.Orbit g n r,Top.coefficient o*
        (((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹*
          ∑'p:SlotPattern (k1+k2),∑'roots:Fin 2→Fin (Top.cut o).components,
            ∑'J:NormalMatching (Top.cut o) (roots 0) (roots 1) p,
              admissibleOrbitalKernel M g m p
                (completeAllocationMatchingEquiv (Top.cut o) (roots 0) (roots 1) p J).1
                (completeAllocationMatchingEquiv (Top.cut o) (roots 0) (roots 1) p J).2.1 x f q T S):=by
      apply Finset.sum_le_sum
      intro o _ho
      apply mul_le_mul' le_rfl
      exact fixed_degree_weight_le_joint_codes_cusp W0 Slices M N (Top.cut o) (Top.cut_stable o)
        (Top.cut_connected o) g m (Top.cut_euler o) hCusp k1 k2 x f q T S B C hf hq
    _=(((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹*
        ∑'p:SlotPattern (k1+k2),∑o:Top.Orbit g n r,Top.coefficient o*
          ∑'roots:Fin 2→Fin (Top.cut o).components,
            ∑'J:NormalMatching (Top.cut o) (roots 0) (roots 1) p,
              admissibleOrbitalKernel M g m p
                (completeAllocationMatchingEquiv (Top.cut o) (roots 0) (roots 1) p J).1
                (completeAllocationMatchingEquiv (Top.cut o) (roots 0) (roots 1) p J).2.1 x f q T S):=by
      rw [←tsum_fintype (L:=.unconditional _)]
      conv_lhs=>arg 1;intro o;rw [mul_left_comm]
      rw [ENNReal.tsum_mul_left]
      congr 1
      conv_lhs=>arg 1;intro o;rw [←ENNReal.tsum_mul_left]
      rw [ENNReal.tsum_comm]
      simp only [tsum_fintype]
    _≤_:=by
      apply mul_le_mul' le_rfl
      apply ENNReal.tsum_le_tsum
      intro p
      by_cases h3:3≤Fintype.card (Vertex p)+1
      · exact actual_pooled_code_catalogue_le Top p h3
          (fun a e=>admissibleOrbitalKernel M g m p a e x f q T S)
      · have hz(a:(Fin (Fintype.card (Vertex p)+1)→ℕ)×
            (Fin n→Fin (Fintype.card (Vertex p)+1)))
            (e:Fin r≃Fin (Fintype.card (SlotPattern.Edge p))):
            admissibleOrbitalKernel M g m p a e x f q T S=0:=by
          by_contra hne
          exact h3 (orbital_kernel_nonzero_three_vertices_cusp M g m hCusp p a e x f q T S hne)
        simp only [hz,tsum_zero,mul_zero,Finset.sum_const_zero,le_refl]

include W0 Slices N in
/-- Complete actual AH two-root catalogue, with no loss from a number
of roots/orbits. Every eligible pair is in exactly one degree fibre. -/
theorem actual_catalogue_weight_le_joint_kernels_cusp
    (Top:MulticurveTopology.{u,v,w,z} G H) (g n r m:ℕ) (hCusp:2*(m+2)<n)
    (x:PositiveLengths r) (f q:ℝ→ℝ) (T S B C:ℝ)
    (hf:HuangTest f T B) (hq:HuangTest q S C):
    (∑o:Top.Orbit g n r,Top.coefficient o*
      ∑roots:Fin 2→Fin (Top.cut o).components,
        if WP.V5.Stage1.PairCutCover.Eligible (Top.cut o) m roots then
          ENNReal.ofReal ((Top.cut o).volumeProduct G x.val*
            rootAverage M (Top.cut o) (Top.cut_stable o) (roots 0) x f T*
            rootAverage M (Top.cut o) (Top.cut_stable o) (roots 1) x q S) else 0)≤
    ∑k1∈Finset.range (m+3),∑k2∈Finset.range (m+3),
      ((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹*
        ∑'p:SlotPattern (k1+k2),
          ∑'a:(Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
            ∑'e:Fin r≃Fin (Fintype.card (SlotPattern.Edge p)),
              admissibleOrbitalKernel M g m p a e x f q T S:=by
  simp_rw [WP.V5.Stage1.PairKernelUpper.eligible_weight_degree_partition,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro k1 _hk1
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro k2 _hk2
  simpa only [Finset.mul_sum] using
    fixed_degree_catalogue_weight_le_cusp W0 Slices M N Top g n r m hCusp k1 k2 x f q T S B C hf hq

end WP.V5.CuspPairCut
