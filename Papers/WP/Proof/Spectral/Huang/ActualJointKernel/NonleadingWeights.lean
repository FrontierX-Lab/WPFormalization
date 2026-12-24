import Papers.WP.Proof.Spectral.Huang.ActualJointKernel.Catalogue
import Papers.WP.Proof.Local.TwoRootOriginalNonleading.Predicate
import Papers.WP.Proof.Local.TwoCarrierExactWP.KernelGuard
import Papers.WP.Proof.Local.TwoRootJointMatching.Weights
import Papers.WP.Proof.Local.TwoRootKernelUpper.RootDegrees

/-! Nonleading restriction of the actual paired Huang cut catalogue. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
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
open WP.V5.Stage1.JointPositiveKernel WP.V5.Stage1.TwoRootContraction
open WP.V5.Stage1
open WP.V5.Stage1.PairKernelUpper WP.V5.Stage1.TwoCarrierExactWP

/-- The intrinsic original nonleading predicate on the same Huang allocation. -/
def nonleadingAdmissibleOrbitalKernel {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    (M : HuangBorderedModuliFamily.{u,v,w} G) (g m : ℕ)
    {n r k1 k2 : ℕ} (p : SlotPattern (k1+k2))
    (a : (Fin (Fintype.card (Vertex p)+1) → ℕ) × (Fin n → Fin (Fintype.card (Vertex p)+1)))
    (e : Fin r ≃ Fin (Fintype.card p.Edge)) (x : PositiveLengths r)
    (f q : ℝ → ℝ) (T S : ℝ) : ℝ≥0∞ :=
  if cutAllocationLeading ((twoRootSkeleton p e).cutData a.1 a.2)
      {selectedRoots p 0, selectedRoots p 1} then 0
  else admissibleOrbitalKernel M g m p a e x f q T S

variable {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
  {hc:CompleteAmbient A} {SB:SourceBundle A hc} (W0:ClassicalWPSource SB)
  (Slices:ClassicalBorderedSlices W0) (M:HuangBorderedModuliFamily.{u,v,w} G)
  (N:NativeBorderedFamilySource Slices M)

include W0 Slices N in
/-- Each actual nonleading ordered root pair retains the same two Huang
weights and the exact original slot factorials in the matched allocations. -/
theorem actual_nonleading_pair_weight_le_joint_codes {n r k1 k2:ℕ}
    (D:MulticurveCutData n r) (st:∀c,WP.Stable (D.genus c) (D.boundaryCount c))
    (hConn:D.ConnectedWithin Finset.univ) (g m:ℕ)
    (hEuler:(∑v:Fin D.components,D.genus v)+r+1=g+D.components)
    (hLarge:2*(m+2)<g) (roots:Fin 2→Fin D.components)
    (he:WP.V5.Stage1.PairCutCover.Eligible D m roots)
    (hNonleading : ¬ cutAllocationLeading D {roots 0, roots 1})
    (L1:Fin k1≃CarrierSide D (roots 0)) (L2:Fin k2≃CarrierSide D (roots 1))
    (x:PositiveLengths r) (f q:ℝ→ℝ) (T S B C:ℝ)
    (hf:HuangTest f T B) (hq:HuangTest q S C):
    ENNReal.ofReal (D.volumeProduct G x.val*rootAverage M D st (roots 0) x f T*
      rootAverage M D st (roots 1) x q S)≤
    ((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹*
      ∑'p:SlotPattern (k1+k2),∑'J:NormalMatching D (roots 0) (roots 1) p,
        nonleadingAdmissibleOrbitalKernel M g m p
          (completeAllocationMatchingEquiv D (roots 0) (roots 1) p J).1
          (completeAllocationMatchingEquiv D (roots 0) (roots 1) p J).2.1 x f q T S:=by
  have hcd:roots 0≠roots 1:=fun hh=>(by decide:(0:Fin 2)≠1) (he.1 hh)
  have hExt:=eligible_contracted_hasExterior D roots he hConn g hEuler hLarge
  have hCover:∀e:Fin r,∃b:Fin 2,D.edgeVertex (e,b)=roots 0 ∨ D.edgeVertex (e,b)=roots 1:=by
    intro e
    obtain ⟨b,i,hbi⟩:=he.2.2 e
    refine ⟨b,?_⟩
    fin_cases i
    · exact Or.inl hbi
    · exact Or.inr hbi
  let weight:(Σp:SlotPattern (k1+k2),NormalMatching D (roots 0) (roots 1) p)→ℝ≥0∞:=fun J=>
    nonleadingAdmissibleOrbitalKernel M g m J.1
      (completeAllocationMatchingEquiv D (roots 0) (roots 1) J.1 J.2).1
      (completeAllocationMatchingEquiv D (roots 0) (roots 1) J.1 J.2).2.1 x f q T S
  let value:=ENNReal.ofReal (D.volumeProduct G x.val*rootAverage M D st (roots 0) x f T*
    rootAverage M D st (roots 1) x q S)
  have hEq (L:Fin k1≃CarrierSide D (roots 0)) (Q:Fin k2≃CarrierSide D (roots 1)):
      weight (allJointMatchingOfLabs D (roots 0) (roots 1) hcd L Q hExt hConn hCover)=value:=by
    let J := allJointMatchingOfLabs D (roots 0) (roots 1) hcd L Q hExt hConn hCover
    let K := completeAllocationMatchingEquiv D (roots 0) (roots 1) J.1 J.2
    let E := (twoRootSkeleton J.1 K.2.1).cutData K.1.1 K.1.2
    let I : D.Isomorphism E := K.2.2.val
    have hr0 : I.vertexEquiv (roots 0) = selectedRoots J.1 0 := K.2.2.property 0
    have hr1 : I.vertexEquiv (roots 1) = selectedRoots J.1 1 := K.2.2.property 1
    have heq := cutAllocationLeading_ordered_isomorphism I roots
    rw [hr0,hr1] at heq
    have hm : ¬ cutAllocationLeading E {selectedRoots J.1 0,selectedRoots J.1 1} :=
      fun h => hNonleading (heq.mpr h)
    change nonleadingAdmissibleOrbitalKernel M g m J.1 K.1 K.2.1 x f q T S = value
    unfold nonleadingAdmissibleOrbitalKernel
    rw [ite_eq_right hm]
    exact (actual_pair_weight_eq_admissible W0 Slices M N D st hConn g m hEuler roots he
      J.1 J.2 x f q T S B C hf hq).symm
  have h:=normalized_weighted_joint_matching_sum_le D (roots 0) (roots 1) hcd hExt hConn hCover weight
  simp_rw [hEq] at h
  rw [physical_label_pair_value D (roots 0) (roots 1) L1 L2 value] at h
  simpa only [weight,ENNReal.tsum_sigma'] using h

include W0 Slices N in
/-- Exact independent degree fibres, each with its original k1! k2!.
The complete AH values remain inside the original catalogue. -/
theorem fixed_degree_nonleading_orbital_weight_le_joint_codes {n r:ℕ}
    (D:MulticurveCutData n r) (st:∀c,WP.Stable (D.genus c) (D.boundaryCount c))
    (hConn:D.ConnectedWithin Finset.univ) (g m:ℕ)
    (hEuler:(∑v:Fin D.components,D.genus v)+r+1=g+D.components)
    (hLarge:2*(m+2)<g) (k1 k2:ℕ) (x:PositiveLengths r)
    (f q:ℝ→ℝ) (T S B C:ℝ) (hf:HuangTest f T B) (hq:HuangTest q S C):
    (∑roots:Fin 2→Fin D.components,
      if (PairCutCover.Eligible D m roots ∧ ¬ cutAllocationLeading D {roots 0, roots 1}) ∧
        Fintype.card (CarrierSide D (roots 0))=k1 ∧ Fintype.card (CarrierSide D (roots 1))=k2 then
        ENNReal.ofReal (D.volumeProduct G x.val*rootAverage M D st (roots 0) x f T*
          rootAverage M D st (roots 1) x q S) else 0)≤
    ((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹*
      ∑'p:SlotPattern (k1+k2),∑'roots:Fin 2→Fin D.components,
        ∑'J:NormalMatching D (roots 0) (roots 1) p,
          nonleadingAdmissibleOrbitalKernel M g m p
            (completeAllocationMatchingEquiv D (roots 0) (roots 1) p J).1
            (completeAllocationMatchingEquiv D (roots 0) (roots 1) p J).2.1 x f q T S:=by
  calc
    _≤∑roots:Fin 2→Fin D.components,
        ((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹*
          ∑'p:SlotPattern (k1+k2),∑'J:NormalMatching D (roots 0) (roots 1) p,
            nonleadingAdmissibleOrbitalKernel M g m p
              (completeAllocationMatchingEquiv D (roots 0) (roots 1) p J).1
              (completeAllocationMatchingEquiv D (roots 0) (roots 1) p J).2.1 x f q T S:=by
      apply Finset.sum_le_sum
      intro roots _hr
      by_cases he:(PairCutCover.Eligible D m roots ∧ ¬ cutAllocationLeading D {roots 0, roots 1}) ∧
          Fintype.card (CarrierSide D (roots 0))=k1 ∧ Fintype.card (CarrierSide D (roots 1))=k2
      · rw [ite_eq_left he]
        let L1:Fin k1≃CarrierSide D (roots 0):=(Fintype.equivFinOfCardEq he.2.1).symm
        let L2:Fin k2≃CarrierSide D (roots 1):=(Fintype.equivFinOfCardEq he.2.2).symm
        exact actual_nonleading_pair_weight_le_joint_codes W0 Slices M N D st hConn g m hEuler hLarge
          roots he.1.1 he.1.2 L1 L2 x f q T S B C hf hq
      · rw [ite_eq_right he]
        exact zero_le
    _=_:=by
      rw [←tsum_fintype (L:=.unconditional _),ENNReal.tsum_mul_left,ENNReal.tsum_comm]

include W0 Slices N in
/-- Actual AH fixed-degree catalogue to all original allocations, with
ONE full orientation index and the two separate slot factorials. -/
theorem fixed_degree_nonleading_orbital_catalogue_weight_le
    (Top:MulticurveTopology.{u,v,w,z} G H) (g n r m:ℕ) (hLarge:2*(m+2)<g)
    (k1 k2:ℕ) (x:PositiveLengths r) (f q:ℝ→ℝ) (T S B C:ℝ)
    (hf:HuangTest f T B) (hq:HuangTest q S C):
    (∑o:Top.Orbit g n r,Top.coefficient o*
      ∑roots:Fin 2→Fin (Top.cut o).components,
        if (PairCutCover.Eligible (Top.cut o) m roots ∧
            ¬ cutAllocationLeading (Top.cut o) {roots 0,roots 1}) ∧
            Fintype.card (CarrierSide (Top.cut o) (roots 0))=k1 ∧
            Fintype.card (CarrierSide (Top.cut o) (roots 1))=k2 then
          ENNReal.ofReal ((Top.cut o).volumeProduct G x.val*
            rootAverage M (Top.cut o) (Top.cut_stable o) (roots 0) x f T*
            rootAverage M (Top.cut o) (Top.cut_stable o) (roots 1) x q S) else 0)≤
    ((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹*
      ∑'p:SlotPattern (k1+k2),
        ∑'a:(Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
          ∑'e:Fin r≃Fin (Fintype.card (SlotPattern.Edge p)),
            nonleadingAdmissibleOrbitalKernel M g m p a e x f q T S:=by
  calc
    _≤∑o:Top.Orbit g n r,Top.coefficient o*
        (((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹*
          ∑'p:SlotPattern (k1+k2),∑'roots:Fin 2→Fin (Top.cut o).components,
            ∑'J:NormalMatching (Top.cut o) (roots 0) (roots 1) p,
              nonleadingAdmissibleOrbitalKernel M g m p
                (completeAllocationMatchingEquiv (Top.cut o) (roots 0) (roots 1) p J).1
                (completeAllocationMatchingEquiv (Top.cut o) (roots 0) (roots 1) p J).2.1 x f q T S):=by
      apply Finset.sum_le_sum
      intro o _ho
      apply mul_le_mul' le_rfl
      exact fixed_degree_nonleading_orbital_weight_le_joint_codes W0 Slices M N (Top.cut o) (Top.cut_stable o)
        (Top.cut_connected o) g m (Top.cut_euler o) hLarge k1 k2 x f q T S B C hf hq
    _=(((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹*
        ∑'p:SlotPattern (k1+k2),∑o:Top.Orbit g n r,Top.coefficient o*
          ∑'roots:Fin 2→Fin (Top.cut o).components,
            ∑'J:NormalMatching (Top.cut o) (roots 0) (roots 1) p,
              nonleadingAdmissibleOrbitalKernel M g m p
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
      exact actual_pooled_code_catalogue_le Top p (slot_vertices_ge_three p)
        (fun a e=>nonleadingAdmissibleOrbitalKernel M g m p a e x f q T S)

include W0 Slices N in
/-- Complete actual AH two-root catalogue, with no loss from a number
of roots/orbits. Every eligible pair is in exactly one degree fibre. -/
theorem actual_nonleading_orbital_catalogue_weight_le_joint_kernels
    (Top:MulticurveTopology.{u,v,w,z} G H) (g n r m:ℕ) (hLarge:2*(m+2)<g)
    (x:PositiveLengths r) (f q:ℝ→ℝ) (T S B C:ℝ)
    (hf:HuangTest f T B) (hq:HuangTest q S C):
    (∑o:Top.Orbit g n r,Top.coefficient o*
      ∑roots:Fin 2→Fin (Top.cut o).components,
        if PairCutCover.Eligible (Top.cut o) m roots ∧ ¬ cutAllocationLeading (Top.cut o) {roots 0,roots 1} then
          ENNReal.ofReal ((Top.cut o).volumeProduct G x.val*
            rootAverage M (Top.cut o) (Top.cut_stable o) (roots 0) x f T*
            rootAverage M (Top.cut o) (Top.cut_stable o) (roots 1) x q S) else 0)≤
    ∑k1∈Finset.range (m+3),∑k2∈Finset.range (m+3),
      ((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹*
        ∑'p:SlotPattern (k1+k2),
          ∑'a:(Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
            ∑'e:Fin r≃Fin (Fintype.card (SlotPattern.Edge p)),
              nonleadingAdmissibleOrbitalKernel M g m p a e x f q T S:=by
  let weight (o : Top.Orbit g n r) (roots : Fin 2 → Fin (Top.cut o).components) :=
    ENNReal.ofReal ((Top.cut o).volumeProduct G x.val *
      rootAverage M (Top.cut o) (Top.cut_stable o) (roots 0) x f T *
      rootAverage M (Top.cut o) (Top.cut_stable o) (roots 1) x q S)
  let masked (o : Top.Orbit g n r) (roots : Fin 2 → Fin (Top.cut o).components) :=
    if cutAllocationLeading (Top.cut o) {roots 0,roots 1} then 0 else weight o roots
  have he (o : Top.Orbit g n r) :=
    eligible_weight_degree_partition (Top.cut o) m (masked o)
  have hL (o : Top.Orbit g n r) (roots : Fin 2 → Fin (Top.cut o).components) :
      (if PairCutCover.Eligible (Top.cut o) m roots ∧
        ¬ cutAllocationLeading (Top.cut o) {roots 0,roots 1} then weight o roots else 0) =
      (if PairCutCover.Eligible (Top.cut o) m roots then masked o roots else 0) := by
    by_cases he : PairCutCover.Eligible (Top.cut o) m roots <;>
      by_cases hl : cutAllocationLeading (Top.cut o) {roots 0,roots 1} <;>
      simp [he,hl,masked]
  have hR (o : Top.Orbit g n r) (roots : Fin 2 → Fin (Top.cut o).components) (k1 k2 : ℕ) :
      (if PairCutCover.Eligible (Top.cut o) m roots ∧
          Fintype.card (CarrierSide (Top.cut o) (roots 0))=k1 ∧
          Fintype.card (CarrierSide (Top.cut o) (roots 1))=k2 then masked o roots else 0) =
        (if (PairCutCover.Eligible (Top.cut o) m roots ∧
          ¬ cutAllocationLeading (Top.cut o) {roots 0,roots 1}) ∧
          Fintype.card (CarrierSide (Top.cut o) (roots 0))=k1 ∧
          Fintype.card (CarrierSide (Top.cut o) (roots 1))=k2 then weight o roots else 0) := by
    by_cases he : PairCutCover.Eligible (Top.cut o) m roots <;>
      by_cases hl : cutAllocationLeading (Top.cut o) {roots 0,roots 1} <;>
      simp [he,hl,masked]
  change (∑o : Top.Orbit g n r,Top.coefficient o *
    ∑roots : Fin 2 → Fin (Top.cut o).components,
      if PairCutCover.Eligible (Top.cut o) m roots ∧ ¬ cutAllocationLeading (Top.cut o) {roots 0,roots 1}
      then weight o roots else 0) ≤ _
  simp_rw [hL,he,hR,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro k1 _hk1
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro k2 _hk2
  simpa only [Finset.mul_sum] using
    fixed_degree_nonleading_orbital_catalogue_weight_le W0 Slices M N Top g n r m hLarge k1 k2 x f q T S B C hf hq

end WP.V5.AHJointKernel
