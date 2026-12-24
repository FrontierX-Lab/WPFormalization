import Papers.WP.Proof.Spectral.Huang.ActualJointKernel.ExactDegree

/-! Exact sum over the original two-root Huang cut catalogue. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal
namespace WP.V5.AHJointKernel
open WP.External WP.Critical WP.External.HyperbolicPacking WP.V5.Spectral
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.CutSlot WP.V5.GenuineChildCut WP.V5.OrbitalVolume
open WP.V5.SourceSlotRealization WP.V5.Stage1.TwoRootSkeleton
open WP.V5.Stage1.JointMatching WP.V5.Stage1.PooledPair
open WP.V5.Stage1.JointPositiveKernel WP.V5.Stage1.PairRigidity

variable {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
  {hc:CompleteAmbient A} {SB:SourceBundle A hc} (W0:ClassicalWPSource SB)
  (Slices:ClassicalBorderedSlices W0) (M:HuangBorderedModuliFamily.{u,v,w} G)
  (N:NativeBorderedFamilySource Slices M)

open WP.V5.Stage1.PairCatalogue
open WP.V5.Stage1.RootedMatchingIndex

private theorem actual_admissible_orbital_pooled_catalogue_eq
    (Top : MulticurveTopology.{u,v,w,z} G H) (g m : ℕ) (hLarge : 2*(m+2)<g)
    {n r k1 k2 : ℕ} (p : SlotPattern (k1+k2)) (x : PositiveLengths r)
    (f q : ℝ→ℝ) (T S : ℝ) :
    let weight := fun a e=>admissibleOrbitalKernel M g m p a e x f q T S
    (∑o : Top.Orbit g n r,Top.coefficient o*
      (∑'rho : Fin 2→Fin (Top.cut o).components,
        ∑'M : NormalMatching (Top.cut o) (rho 0) (rho 1) p,
          weight (completeAllocationMatchingEquiv (Top.cut o) (rho 0) (rho 1) p M).1
            (completeAllocationMatchingEquiv (Top.cut o) (rho 0) (rho 1) p M).2.1))=
      ∑'a,∑'e,weight a e:=by
  intro weight
  calc
    _=(∑'o : Top.Orbit g n r,∑'a,∑'e,Top.coefficient o*
        (∑'rho : Fin 2→Fin (Top.cut o).components,
          ∑'_I : RootedMatching (Top.cut o) ((twoRootSkeleton p e).cutData a.1 a.2)
            rho (selectedRoots p),weight a e)):=by
      rw [tsum_fintype]
      apply Finset.sum_congr rfl
      intro o _ho
      rw [pooled_code_matching_tsum (Top.cut o) p weight,←ENNReal.tsum_mul_left]
      apply tsum_congr
      intro a
      exact (ENNReal.tsum_mul_left).symm
    _=(∑'a,∑'e,∑'o : Top.Orbit g n r,Top.coefficient o*
        (∑'rho : Fin 2→Fin (Top.cut o).components,
          ∑'_I : RootedMatching (Top.cut o) ((twoRootSkeleton p e).cutData a.1 a.2)
            rho (selectedRoots p),weight a e)):=by
      rw [ENNReal.tsum_comm]
      apply tsum_congr
      intro a
      rw [ENNReal.tsum_comm]
    _ = _ := by
      apply tsum_congr
      intro a
      apply tsum_congr
      intro e
      by_cases hZero : weight a e=0
      · simp only [hZero,tsum_zero,mul_zero]
      let E := (twoRootSkeleton p e).cutData a.1 a.2
      have hAd : ((∑v,a.1 v)+r+1=g+(Fintype.card (Vertex p)+1)) ∧
          (∀i:Fin 2,2*a.1 (selectedRoots p i)+E.boundaryCount (selectedRoots p i)≤ m+2) ∧
          (twoRootSkeleton p e).Connected := by
        by_contra h
        apply hZero
        dsimp only [E] at h
        simp only [weight,admissibleOrbitalKernel,ite_eq_right h]
      have hStable : ∀v, WP.Stable (E.genus v) (E.boundaryCount v) := by
        by_contra h
        apply hZero
        dsimp only [E] at h hAd
        simp only [weight,admissibleOrbitalKernel,ite_eq_left hAd,independentOrbitalKernel,dite_eq_right h]
      have hConnected : E.ConnectedWithin Finset.univ := by
        have h := hAd.2.2
        dsimp only [E,CutSkeleton.Connected,CutSkeleton.emptyCuspData,CutSkeleton.cutData,
          MulticurveCutData.ConnectedWithin,MulticurveCutData.AdjacentWithin] at h ⊢
        exact h
      have h3 : 3≤E.components := orbital_kernel_nonzero_three_vertices M g m hLarge p a e x f q T S hZero
      simpa only [tsum_fintype] using actual_catalogue_ordered_root_weight Top E hStable hConnected h3 hAd.1
        (selectedRoots p) (weight a e)

include W0 Slices N in
/-- Actual AH fixed-degree catalogue to all original allocations, with
ONE full orientation index and the two separate slot factorials. -/
theorem fixed_degree_catalogue_weight_eq
    (Top:MulticurveTopology.{u,v,w,z} G H) (g n r m:ℕ) (hLarge:2*(m+2)<g)
    (k1 k2:ℕ) (x:PositiveLengths r) (f q:ℝ→ℝ) (T S B C:ℝ)
    (hf:HuangTest f T B) (hq:HuangTest q S C):
    (∑o:Top.Orbit g n r,Top.coefficient o*
      ∑roots:Fin 2→Fin (Top.cut o).components,
        if WP.V5.Stage1.PairCutCover.Eligible (Top.cut o) m roots ∧
            Fintype.card (CarrierSide (Top.cut o) (roots 0))=k1 ∧
            Fintype.card (CarrierSide (Top.cut o) (roots 1))=k2 then
          ENNReal.ofReal ((Top.cut o).volumeProduct G x.val*
            rootAverage M (Top.cut o) (Top.cut_stable o) (roots 0) x f T*
            rootAverage M (Top.cut o) (Top.cut_stable o) (roots 1) x q S) else 0)=
    ((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹*
      ∑'p:SlotPattern (k1+k2),
        ∑'a:(Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
          ∑'e:Fin r≃Fin (Fintype.card (SlotPattern.Edge p)),
            admissibleOrbitalKernel M g m p a e x f q T S:=by
  calc
    _=∑o:Top.Orbit g n r,Top.coefficient o*
        (((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹*
          ∑'p:SlotPattern (k1+k2),∑'roots:Fin 2→Fin (Top.cut o).components,
            ∑'J:NormalMatching (Top.cut o) (roots 0) (roots 1) p,
              admissibleOrbitalKernel M g m p
                (completeAllocationMatchingEquiv (Top.cut o) (roots 0) (roots 1) p J).1
                (completeAllocationMatchingEquiv (Top.cut o) (roots 0) (roots 1) p J).2.1 x f q T S):=by
      apply Finset.sum_congr rfl
      intro o _ho
      congr 1
      exact fixed_degree_weight_eq_joint_codes W0 Slices M N (Top.cut o) (Top.cut_stable o)
        (Top.cut_connected o) g m (Top.cut_euler o) hLarge k1 k2 x f q T S B C hf hq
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
    _ = _ := by
      congr 1
      apply tsum_congr
      intro p
      exact actual_admissible_orbital_pooled_catalogue_eq M Top g m hLarge p x f q T S

include W0 Slices N in
/-- Complete actual AH two-root catalogue, with no loss from a number
of roots/orbits. Every eligible pair is in exactly one degree fibre. -/
theorem actual_catalogue_weight_eq_joint_kernels
    (Top:MulticurveTopology.{u,v,w,z} G H) (g n r m:ℕ) (hLarge:2*(m+2)<g)
    (x:PositiveLengths r) (f q:ℝ→ℝ) (T S B C:ℝ)
    (hf:HuangTest f T B) (hq:HuangTest q S C):
    (∑o:Top.Orbit g n r,Top.coefficient o*
      ∑roots:Fin 2→Fin (Top.cut o).components,
        if WP.V5.Stage1.PairCutCover.Eligible (Top.cut o) m roots then
          ENNReal.ofReal ((Top.cut o).volumeProduct G x.val*
            rootAverage M (Top.cut o) (Top.cut_stable o) (roots 0) x f T*
            rootAverage M (Top.cut o) (Top.cut_stable o) (roots 1) x q S) else 0)=
    ∑k1∈Finset.range (m+3),∑k2∈Finset.range (m+3),
      ((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹*
        ∑'p:SlotPattern (k1+k2),
          ∑'a:(Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
            ∑'e:Fin r≃Fin (Fintype.card (SlotPattern.Edge p)),
              admissibleOrbitalKernel M g m p a e x f q T S:=by
  simp_rw [WP.V5.Stage1.PairKernelUpper.eligible_weight_degree_partition,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k1 _hk1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k2 _hk2
  simpa only [Finset.mul_sum] using
    fixed_degree_catalogue_weight_eq W0 Slices M N Top g n r m hLarge k1 k2 x f q T S B C hf hq

end WP.V5.AHJointKernel
