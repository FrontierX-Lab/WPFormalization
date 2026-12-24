import Papers.WP.Proof.Local.TwoRootOriginalNonleading.CatalogueWeight
import Papers.WP.Proof.Local.TwoRootOriginalNonleading.PointwiseBound
import Papers.WP.Proof.Local.TwoRootExactMatching.CompleteInverse

/-! The complete original root fibre and its independent allocation codes
have equal WP values. Both directions use the same two physical pieces. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators
universe u v w z

namespace WP.V5.Stage1.JointPositiveKernel

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.RawFibre WP.V5.ActualSignedFibre WP.V5.ActualCutFibres WP.V5.GenuineChildCut
open WP.V5.SourceSlotRealization WP.V5.Local.CutSlot WP.V5.CutSupport
open WP.V5.Stage1.JointMatching WP.V5.Stage1.PooledPair WP.V5.Stage1.OrderedPairCut
open WP.V5.Stage1.JointMatchingExact WP.V5.Stage1.TwoRootContraction
open WP.V5.Stage1.PairKernelUpper WP.V5.Stage1.TwoRootSkeleton

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}
  {SB : SourceBundle A hc} (W : ClassicalWPSource SB) (S : ClassicalBorderedSlices W)
  (F : FibreFamily G)
  (hF : ∀ (g n : ℕ) (st : WP.Stable g n) (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i)
    (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j)
    (rho : MarkedRepresentation (W.typeData g n st).referencePeripheral L),
    F g n st L hL R hR j hj f ((S.typeSource g n st).toOriginal L hL (toModuli rho)) =
      signedFibre (representedCoreGroup (W.typeData g n st).referencePeripheral L rho)
        R j (extendWindowTest f.val))

variable {n r k₁ k₂ : ℕ} (D : MulticurveCutData n r) (g M : ℕ)
  (x : PositiveLengths r) (R Q : ℝ) (hR : 0 ≤ R) (hQ : 0 ≤ Q)
  (j k : ℕ) (hj : 0 < j) (hk : 0 < k) (f : BorelWindowTest R j) (q : BorelWindowTest Q k)
  (rho : Fin 2 → Fin D.components)

private def matchingNonleadingWeight
    (p : SlotPattern (k₁ + k₂)) (N : NormalMatching D (rho 0) (rho 1) p) : ℝ≥0∞ :=
  let c := completeAllocationMatchingEquiv D (rho 0) (rho 1) p N
  nonleadingAllocationKernel F g M p c.1 c.2.1 x R Q hR hQ j k hj hk f q

private theorem matching_nonleading_roots
    (p : SlotPattern (k₁ + k₂)) (N : NormalMatching D (rho 0) (rho 1) p)
    (hN : matchingNonleadingWeight F D g M x R Q hR hQ j k hj hk f q rho p N ≠ 0) :
    NonleadingPairEligible D M rho ∧
      Fintype.card (CarrierSide D (rho 0)) = k₁ ∧ Fintype.card (CarrierSide D (rho 1)) = k₂ := by
  classical
  let c := completeAllocationMatchingEquiv D (rho 0) (rho 1) p N
  have hRoots : (fun i => c.2.2.val.vertexEquiv (rho i)) = selectedRoots p := by
    funext i
    fin_cases i
    · exact c.2.2.property 0
    · exact c.2.2.property 1
  obtain ⟨_, _, _, hNominal⟩ :=
    nonleading_allocation_support F g M p c.1 c.2.1 x R Q hR hQ j k hj hk f q hN
  have hActual := (nonleadingPairEligible_isomorphism c.2.2.val M rho).mpr
    (by simpa only [hRoots] using hNominal)
  let labels := physicalLabels D (rho 0) (rho 1) ⟨p,N⟩
  exact ⟨hActual,by simpa only [Fintype.card_fin] using Fintype.card_congr labels.1.symm,
    by simpa only [Fintype.card_fin] using Fintype.card_congr labels.2.symm⟩

variable (st : ∀ c, WP.Stable (D.genus c) (D.boundaryCount c))

private def rootPairWPValue : ℝ≥0∞ :=
  ∫⁻ Y : PieceTuple (G := G) D x.val,
    componentFibre W S D st R j (fun a => ENNReal.ofReal (extendWindowTest f.val a))
      (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal (rho 0) ⟨x,Y⟩ *
    componentFibre W S D st Q k (fun a => ENNReal.ofReal (extendWindowTest q.val a))
      (measurable_extendWindowTest q.val q.property.1).ennreal_ofReal (rho 1) ⟨x,Y⟩
    ∂pieceWP (G := G) D x.val

set_option maxHeartbeats 5500000 in
-- The complete label equivalence and the two dependent physical integrals elaborate together.
open Classical in
include hF in
/-- The exact original fixed-degree WP identity. Every ineligible
physical root has zero independent code weight, and eligible roots use
the complete bijection with their two separately labelled slot sets. -/
theorem nonleading_root_value_eq_allocation_sum
    (hConn : D.ConnectedWithin Finset.univ)
    (hEuler : (∑ v : Fin D.components, D.genus v) + r + 1 = g + D.components)
    (hLarge : 2 * (M + 2) < g) :
    (if NonleadingPairEligible D M rho ∧
        Fintype.card (CarrierSide D (rho 0)) = k₁ ∧ Fintype.card (CarrierSide D (rho 1)) = k₂ then
      rootPairWPValue W S D x R Q j k f q rho st else 0) =
      ((k₁.factorial : ℝ≥0∞)*(k₂.factorial : ℝ≥0∞))⁻¹ *
        ∑' p : SlotPattern (k₁ + k₂), ∑' N : NormalMatching D (rho 0) (rho 1) p,
          matchingNonleadingWeight F D g M x R Q hR hQ j k hj hk f q rho p N := by
  let value := rootPairWPValue W S D x R Q j k f q rho st
  let weight (N : Σp : SlotPattern (k₁ + k₂),NormalMatching D (rho 0) (rho 1) p) :=
    matchingNonleadingWeight F D g M x R Q hR hQ j k hj hk f q rho N.1 N.2
  by_cases hE : NonleadingPairEligible D M rho ∧
      Fintype.card (CarrierSide D (rho 0)) = k₁ ∧ Fintype.card (CarrierSide D (rho 1)) = k₂
  · rw [ite_eq_left hE]
    have hcd : rho 0 ≠ rho 1 := fun h => (by decide : (0 : Fin 2) ≠ 1) (hE.1.1.1 h)
    have hExt := eligible_contracted_hasExterior D rho hE.1.1 hConn g hEuler hLarge
    have hCover (d : Fin r) :
        ∃ b : Fin 2, D.edgeVertex (d, b) = rho 0 ∨ D.edgeVertex (d, b) = rho 1 := by
      obtain ⟨b,i,hb⟩ := hE.1.1.2.2 d
      refine ⟨b,?_⟩
      fin_cases i
      · exact Or.inl hb
      · exact Or.inr hb
    let e := completeJointMatchingEquiv (k1 := k₁) (k2 := k₂) D (rho 0) (rho 1)
      hcd hExt hConn hCover
    let L₁ := (Fintype.equivFinOfCardEq hE.2.1).symm
    let L₂ := (Fintype.equivFinOfCardEq hE.2.2).symm
    have hWeight (N : Σp : SlotPattern (k₁ + k₂),NormalMatching D (rho 0) (rho 1) p) :
        weight N = value := by
      let c := completeAllocationMatchingEquiv D (rho 0) (rho 1) N.1 N.2
      have hRoots : (fun i => c.2.2.val.vertexEquiv (rho i)) = selectedRoots N.1 := by
        funext i
        fin_cases i
        · exact c.2.2.property 0
        · exact c.2.2.property 1
      have hN := (nonleadingPairEligible_isomorphism c.2.2.val M rho).mp hE.1
      rw [hRoots] at hN
      change nonleadingAllocationKernel F g M N.1 c.1 c.2.1 x R Q hR hQ j k hj hk f q = value
      rw [nonleadingAllocationKernel,ite_eq_right hN.2]
      exact (actual_eligible_product_eq_admissible_kernel W S F hF D st hConn g M hEuler rho hE.1.1
        N.1 N.2 x R Q hR hQ j k hj hk f q).symm
    have hSum : (∑' N,weight N) = ∑ _Lc : Fin k₁ ≃ CarrierSide D (rho 0),
        ∑ _Ld : Fin k₂ ≃ CarrierSide D (rho 1),value := by
      rw [← e.tsum_eq weight,tsum_fintype,Fintype.sum_prod_type]
      simp only [hWeight]
    change value = ((k₁.factorial : ℝ≥0∞)*(k₂.factorial : ℝ≥0∞))⁻¹ *
      ∑' p : SlotPattern (k₁ + k₂), ∑' N : NormalMatching D (rho 0) (rho 1) p,weight ⟨p,N⟩
    rw [← ENNReal.tsum_sigma',hSum,physical_label_pair_value D (rho 0) (rho 1) L₁ L₂ value]
  · rw [ite_eq_right hE]
    have hz (p : SlotPattern (k₁ + k₂)) (N : NormalMatching D (rho 0) (rho 1) p) :
        matchingNonleadingWeight F D g M x R Q hR hQ j k hj hk f q rho p N = 0 := by
      by_contra hn
      exact hE (matching_nonleading_roots F D g M x R Q hR hQ j k hj hk f q rho p N hn)
    simp only [hz,tsum_zero,mul_zero]

section PhysicalCatalogue

variable (T : MulticurveTopology.{u, v, w, z} G H)

set_option maxHeartbeats 5500000 in
-- The catalogue interchanges the universe-polymorphic dependent allocation sums.
open Classical in
include hF in
/-- Exact physical WP catalogue readout at the two original root degrees. -/
theorem fixed_degree_nonleading_catalogue_wp_eq_kernel (hLarge : 2 * (M + 2) < g) (k₁ k₂ : ℕ) :
    (∑ o : T.Orbit g n r, T.coefficient o*
      (∑ roots : Fin 2 → Fin (T.cut o).components,
        if NonleadingPairEligible (T.cut o) M roots ∧
          Fintype.card (CarrierSide (T.cut o) (roots 0)) = k₁ ∧
          Fintype.card (CarrierSide (T.cut o) (roots 1)) = k₂ then
          rootPairWPValue W S (T.cut o) x R Q j k f q roots (T.cut_stable o) else 0)) =
      ((k₁.factorial : ℝ≥0∞)*(k₂.factorial : ℝ≥0∞))⁻¹*
        ∑' p : SlotPattern (k₁ + k₂),
          ∑' a : (Fin (Fintype.card (Vertex p)+1) → ℕ) ×
            (Fin n → Fin (Fintype.card (Vertex p)+1)),
          ∑' e : Fin r ≃ Fin (Fintype.card (SlotPattern.Edge p)),
            nonleadingAllocationKernel F g M p a e x R Q hR hQ j k hj hk f q := by
  let c := ((k₁.factorial : ℝ≥0∞)*(k₂.factorial : ℝ≥0∞))⁻¹
  let V (o : T.Orbit g n r) (p : SlotPattern (k₁ + k₂))
      (roots : Fin 2 → Fin (T.cut o).components) :=
    ∑' N : NormalMatching (T.cut o) (roots 0) (roots 1) p,
      matchingNonleadingWeight F (T.cut o) g M x R Q hR hQ j k hj hk f q roots p N
  calc
    _ = ∑ o : T.Orbit g n r, T.coefficient o*
        (∑ roots : Fin 2 → Fin (T.cut o).components,
          c * ∑' p : SlotPattern (k₁ + k₂), V o p roots) := by
      apply Finset.sum_congr rfl
      intro o _
      congr 1
      apply Finset.sum_congr rfl
      intro roots _
      exact nonleading_root_value_eq_allocation_sum W S F hF (T.cut o) g M x R Q hR hQ j k hj hk
        f q roots (T.cut_stable o) (T.cut_connected o) (T.cut_euler o) hLarge
    _ = ∑' o : T.Orbit g n r, T.coefficient o*
        (c*∑' p : SlotPattern (k₁ + k₂), ∑' roots, V o p roots) := by
      rw [tsum_fintype]
      apply Finset.sum_congr rfl
      intro o _
      congr 1
      rw [← tsum_fintype (L := .unconditional _) (fun roots : Fin 2 → Fin (T.cut o).components =>
        c*∑' p : SlotPattern (k₁ + k₂), V o p roots)]
      simp only [← ENNReal.tsum_mul_left]
      exact ENNReal.tsum_comm
    _ = c*∑' o : T.Orbit g n r, ∑' p : SlotPattern (k₁ + k₂),
        T.coefficient o*∑' roots,V o p roots := by
      simp only [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro o
      apply tsum_congr
      intro p
      apply tsum_congr
      intro roots
      ac_rfl
    _ = c * ∑' p : SlotPattern (k₁ + k₂),
        ∑ o : T.Orbit g n r, T.coefficient o * ∑' roots, V o p roots := by
      rw [ENNReal.tsum_comm]
      simp only [tsum_fintype]
    _ = _ := by
      apply congrArg (fun t : ℝ≥0∞ => c*t)
      apply tsum_congr
      intro p
      exact actual_nonleading_pooled_catalogue_eq T F g M p x R Q hR hQ j k hj hk f q hLarge

set_option maxHeartbeats 5500000 in
-- Partitioning by both root degrees simplifies several dependent catalogue sums.
include hF in
/-- The whole original nonleading two-root WP locus and the independent
eligible graph catalogue give the same integral on every common physical
length vector. The two distinct slot factorials are retained. -/
theorem actual_nonleading_catalogue_wp_eq_joint_kernels (hLarge : 2 * (M + 2) < g) :
    (∑ o : T.Orbit g n r,T.coefficient o*
      (∫⁻Y : PieceTuple (G := G) (T.cut o) x.val,
        nonleadingPairObservableOnRepresentative W S (T.cut o) (T.cut_stable o) M R Q j k
          (fun a => ENNReal.ofReal (extendWindowTest f.val a))
          (fun a => ENNReal.ofReal (extendWindowTest q.val a)) ⟨x,Y⟩
          ∂pieceWP (G := G) (T.cut o) x.val)) =
      ∑ k₁ ∈ Finset.range (M+3),∑ k₂ ∈ Finset.range (M+3),
        ((k₁.factorial : ℝ≥0∞)*(k₂.factorial : ℝ≥0∞))⁻¹*
          ∑' p : SlotPattern (k₁ + k₂),
            ∑' a : (Fin (Fintype.card (Vertex p)+1) → ℕ) ×
              (Fin n → Fin (Fintype.card (Vertex p)+1)),
              ∑' e : Fin r ≃ Fin (Fintype.card (SlotPattern.Edge p)),
                nonleadingAllocationKernel F g M p a e x R Q hR hQ j k hj hk f q := by
  classical
  simp_rw [nonleadingPairObservableOnRepresentative_eq W S _ _ M R Q j k
    (fun a => ENNReal.ofReal (extendWindowTest f.val a))
    (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal
    (fun a => ENNReal.ofReal (extendWindowTest q.val a))
    (measurable_extendWindowTest q.val q.property.1).ennreal_ofReal]
  simp_rw [nonleading_pairObservable_degree_partition,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k₁ _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k₂ _
  simpa only [Finset.mul_sum,rootPairWPValue] using
    fixed_degree_nonleading_catalogue_wp_eq_kernel W S F hF g M x R Q hR hQ j k hj hk f q
      T hLarge k₁ k₂

end PhysicalCatalogue

end WP.V5.Stage1.JointPositiveKernel
