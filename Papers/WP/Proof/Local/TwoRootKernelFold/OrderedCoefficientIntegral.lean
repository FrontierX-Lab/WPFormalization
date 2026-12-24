import Papers.WP.Proof.Local.TwoRootKernelFold.SignedOrderedKernel
import Papers.WP.Proof.Local.TwoRootKernelFold.EmptyOrderedKernel
import Papers.WP.Proof.Local.TwoCarrierTypedOuter.Source

/-! The full original signed physical coefficient integral at fixed ordered types. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z
open Set MeasureTheory
open scoped Classical ENNReal BigOperators

namespace WP.V5.Stage1.PairKernelFold
open WP.V5.Stage1.PairTypedEdges WP.V5.Stage1.PairHistogram WP.V5.Stage1.FullJointMatching
open WP.V5.Stage1.FullPairSource
open WP.External WP.Critical WP.V5.Local WP.V5.Local.TupleIntegral WP.V5.RawFibre
open WP.External.HyperbolicPacking WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.GenuineChildCut WP.V5.SourceSlotRealization WP.V5.CutEdgeReindex
open WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.PairSourceWeight WP.V5.Stage1.PositivePairSource
open WP.V5.Stage1.PairTypedSigned WP.V5.Stage1.PairTypedOuter WP.V5.Stage1.PairSigned
open WP.V5.Stage1.PairSignedKernel WP.V5.Stage1.RootedGenus WP.V5.Spectral
open WP.V5.ActualSignedFibre WP.V5.ActualCutFibres
open WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.SkeletonSeries WP.Task2.CoefficientsWindows

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}
  {SB : SourceBundle A hc} (W0 : ClassicalWPSource SB) (S0 : ClassicalBorderedSlices W0)
  (F : FibreFamily G)
  (hF : ∀ (g n : ℕ) (st : WP.Stable g n) (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i)
      (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j)
      (rho : MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
    F g n st L hL R hR j hj f ((S0.typeSource g n st).toOriginal L hL (toModuli rho)) =
      signedFibre (representedCoreGroup (W0.typeData g n st).referencePeripheral L rho)
        R j (extendWindowTest f.val))


/-- Extend the two prescribed coordinates by zero. Exterior coordinates
of this auxiliary vector are overwritten by the full boundary graph sum. -/
private def orderedRootVector {k1 k2 : ℕ} (p : SlotPattern (k1+k2))
    (a : Fin 2 → ℕ) : Fin (Fintype.card (Vertex p)+1) → ℕ :=
  fun v => if v = selectedRoots p 0 then a 0
    else if v = selectedRoots p 1 then a 1 else 0

private theorem orderedRootVector_comp {k1 k2 : ℕ} (p : SlotPattern (k1+k2))
    (a : Fin 2 → ℕ) : orderedRootVector p a ∘ selectedRoots p = a := by
  have hne : selectedRoots p 1 ≠ selectedRoots p 0 :=
    fun h => (by decide : (1 : Fin 2) ≠ 0) (selectedRoots_injective p h)
  funext i
  fin_cases i
  · simp [orderedRootVector]
  · change orderedRootVector p a (selectedRoots p (1 : Fin 2)) = a 1
    unfold orderedRootVector
    rw [ite_eq_right hne, ite_eq_left rfl]

/-- Outside the original stability, connectivity and inherited-cusp
constraints, no full histogram can contribute to the exterior sector. -/
theorem printed_signed_exterior_infeasible {k1 k2 : ℕ} (p : SlotPattern (k1+k2))
    (g n : ℕ) (tg ta : Fin 2 → ℕ)
    (x : PositiveLengths (Fintype.card p.Edge))
    (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) (j k : ℕ) (hj : 0 < j) (hk : 0 < k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k)
    (hBad : ¬ ((twoRootSkeleton p (Equiv.refl _)).Connected ∧ ta 0 + ta 1 ≤ n ∧
      WP.Stable (tg 0) (ta 0 + k1) ∧ WP.Stable (tg 1) (ta 1 + k2))) :
    (∑' t : ExteriorInner n p,
      printedSignedTerm F g n k1 k2 tg ta R S hR hS j k hj hk f q (.inl ⟨p,t⟩) x) = 0 := by
  have hZero (t : ExteriorInner n p) :
      printedSignedTerm F g n k1 k2 tg ta R S hR hS j k hj hk f q (.inl ⟨p,t⟩) x = 0 := by
    change _ * ((if ExteriorTypes p t.1 t.2.val tg ta ∧ _ ∧ _ ∧ _ then _ else 0) * _) = 0
    split_ifs with ht
    · exfalso
      apply hBad
      refine ⟨ht.2.2.1, ?_, ?_, ?_⟩
      · have ha := (Finset.mem_finsuppAntidiag.mp t.2.property).1
        have hi : selectedRoots p 0 ≠ selectedRoots p 1 :=
          fun he => (by decide : (0 : Fin 2) ≠ 1) (selectedRoots_injective p he)
        have hs : (∑ v ∈ {selectedRoots p 0, selectedRoots p 1}, t.2.val v) ≤
            ∑ v, t.2.val v :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        rw [Finset.sum_pair hi, (ht.1 0).2, (ht.1 1).2] at hs
        exact hs.trans_eq ha
      · simpa only [first_degree, (ht.1 0).1, (ht.1 0).2, Nat.add_comm] using
          ht.2.1 (selectedRoots p 0)
      · simpa only [second_degree, (ht.1 1).1, (ht.1 1).2, Nat.add_comm] using
          ht.2.1 (selectedRoots p 1)
    · simp only [zero_mul, mul_zero]
  simp only [hZero, tsum_zero]

/-- The complete coefficient ratio on each original exterior pattern. -/
def orderedExteriorCoefficient {k1 k2 : ℕ} (p : SlotPattern (k1+k2))
    (g n : ℕ) (tg ta : Fin 2 → ℕ)
    (x : PositiveLengths (Fintype.card p.Edge))
    (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) (j k : ℕ) (hj : 0 < j) (hk : 0 < k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k) : ℝ :=
  if hs : (twoRootSkeleton p (Equiv.refl _)).Connected ∧ ta 0 + ta 1 ≤ n ∧
      WP.Stable (tg 0) (ta 0 + k1) ∧ WP.Stable (tg 1) (ta 1 + k2) then
    let h := orderedRootVector p tg
    let d := orderedRootVector p ta
    have hs0 : WP.Stable (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1) := by
      have hg : h (selectedRoots p 0) = tg 0 := congrFun (orderedRootVector_comp p tg) 0
      have ha : d (selectedRoots p 0) = ta 0 := congrFun (orderedRootVector_comp p ta) 0
      rw [hg, ha]
      exact hs.2.2.1
    have hs1 : WP.Stable (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2) := by
      have hg : h (selectedRoots p 1) = tg 1 := congrFun (orderedRootVector_comp p tg) 1
      have ha : d (selectedRoots p 1) = ta 1 := congrFun (orderedRootVector_comp p ta) 1
      rw [hg, ha]
      exact hs.2.2.2
    let T := twoRootSkeleton p (Equiv.refl _)
    let U : Finset _ := {selectedRoots p 0, selectedRoots p 1}
    let L0 := firstSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm x)
    let L1 := secondSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm x)
    let t0 := sourceWPIntegral F (h (selectedRoots p 0)) (d (selectedRoots p 0)) k1 hs0
      L0.val L0.property R hR j hj f /
      wpVolume G (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1)
        (carrierBoundaryLengths (d (selectedRoots p 0)) L0.val)
    let t1 := sourceWPIntegral F (h (selectedRoots p 1)) (d (selectedRoots p 1)) k2 hs1
      L1.val L1.property S hS k hk q /
      wpVolume G (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2)
        (carrierBoundaryLengths (d (selectedRoots p 1)) L1.val)
    ((∏ e, x.val e) / ((k1.factorial : ℝ)*(k2.factorial : ℝ))) *
      ((if genusDeficit (Fintype.card p.Edge) (Fintype.card (Vertex p)+1) U h ≤ g then
        ((n : ℝ)*(2*Real.pi^2)^((p.selfPairs : ℤ)-(k1 : ℤ)-(k2 : ℤ)) /
          ((d (selectedRoots p 0)).factorial * (d (selectedRoots p 1)).factorial)) *
        rootVolumeProduct P G T U h d x.val *
        (PowerSeries.coeff (n-(d (selectedRoots p 0)+d (selectedRoots p 1)))
          (boundaryGraphSeries P G (outsideDegrees T U) (outsideLengths T U x.val) g
            (genusDeficit (Fintype.card p.Edge) (Fintype.card (Vertex p)+1) U h)) /
            realCoeff (iteratedDeriv 1 (Phi P g)) (n-1))
      else 0) * (t0*t1))
  else 0

include hF in
theorem printed_signed_exterior_eq_orderedCoefficient {k1 k2 : ℕ} (p : SlotPattern (k1+k2))
    (g n : ℕ) (tg ta : Fin 2 → ℕ)
    (x : PositiveLengths (Fintype.card p.Edge))
    (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) (j k : ℕ) (hj : 0 < j) (hk : 0 < k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k)
    (hn : 1 ≤ n) (hParent : WP.Stable g n) :
    (∑' t : ExteriorInner n p,
      printedSignedTerm F g n k1 k2 tg ta R S hR hS j k hj hk f q (.inl ⟨p,t⟩) x) =
      orderedExteriorCoefficient F p g n tg ta x R S hR hS j k hj hk f q := by
  unfold orderedExteriorCoefficient
  split_ifs with hs
  · let h := orderedRootVector p tg
    let d := orderedRootVector p ta
    have hh : h ∘ selectedRoots p = tg := orderedRootVector_comp p tg
    have hd : d ∘ selectedRoots p = ta := orderedRootVector_comp p ta
    have hN : d (selectedRoots p 0) + d (selectedRoots p 1) ≤ n := by
      have ha0 : d (selectedRoots p 0) = ta 0 := congrFun hd 0
      have ha1 : d (selectedRoots p 1) = ta 1 := congrFun hd 1
      rw [ha0, ha1]
      exact hs.2.1
    have hs0 : WP.Stable (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1) := by
      have hg : h (selectedRoots p 0) = tg 0 := congrFun (orderedRootVector_comp p tg) 0
      have ha : d (selectedRoots p 0) = ta 0 := congrFun (orderedRootVector_comp p ta) 0
      rw [hg, ha]
      exact hs.2.2.1
    have hs1 : WP.Stable (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2) := by
      have hg : h (selectedRoots p 1) = tg 1 := congrFun (orderedRootVector_comp p tg) 1
      have ha : d (selectedRoots p 1) = ta 1 := congrFun (orderedRootVector_comp p ta) 1
      rw [hg, ha]
      exact hs.2.2.2
    have hCoeff := printed_signed_exterior_coefficient_density W0 S0 F hF p hs.1
      h d g hn hParent hN hs0 hs1 x R S hR hS j k hj hk f q
    simpa only [hh, hd] using hCoeff
  · exact printed_signed_exterior_infeasible F p g n tg ta x R S hR hS j k hj hk f q hs

/-- The no-exterior sector with its true normalized empty numerator. -/
def orderedEmptyCoefficient {k1 k2 : ℕ} (p : EmptyPatternIndex (k1+k2))
    (g n : ℕ) (tg ta : Fin 2 → ℕ)
    (x : PositiveLengths (Fintype.card (EmptyPair p.val)))
    (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) (j k : ℕ) (hj : 0 < j) (hk : 0 < k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k) : ℝ :=
  let T := emptySkeleton p.val p.property (Equiv.refl _)
  let Q : ℝ := 2 * Real.pi ^ 2
  let r := Fintype.card (EmptyPair p.val)
  if ta 0 + ta 1 = n ∧ (∀ i, WP.Stable (tg i) (T.degree i + ta i)) ∧
    T.Connected ∧ (tg 0 + tg 1) + r + 1 = g + 2 then
    ((∏ e, x.val e) / ((k1.factorial : ℝ)*(k2.factorial : ℝ))) *
      (((n : ℝ)*Q^(-(r : ℤ))) / (((ta 0).factorial : ℝ)*((ta 1).factorial : ℝ))) *
      (emptySignedKernel F p.val p.property (tg 0) (tg 1) (ta 0) (ta 1) x
          R S hR hS j k hj hk f q /
        (Q ^ WP.dimension (tg 0) (ta 0 + k1) * Q ^ WP.dimension (tg 1) (ta 1 + k2))) *
      (realCoeff (iteratedDeriv 1 (Phi P g)) (n-1))⁻¹
  else 0

/-- The signed paper coefficient integral with both original pattern spaces.
Its inner measure is the common physical length measure in each sector. -/
def originalOrderedCoefficientIntegral (g n k1 k2 : ℕ) (tg ta : Fin 2 → ℕ)
    (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) (j k : ℕ) (hj : 0 < j) (hk : 0 < k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k) : ℝ :=
  (∑' p : SlotPattern (k1+k2), ∫ x : PositiveLengths (Fintype.card p.Edge),
    orderedExteriorCoefficient F p g n tg ta x R S hR hS j k hj hk f q ∂positiveLengthMeasure) +
  (∑' p : EmptyPatternIndex (k1+k2),
    ∫ x : PositiveLengths (Fintype.card (EmptyPair p.val)),
      orderedEmptyCoefficient F p g n tg ta x R S hR hS j k hj hk f q ∂positiveLengthMeasure)

include hF in
theorem nestedPrintedIntegral_eq_originalOrderedCoefficientIntegral
    (g n k1 k2 : ℕ) (tg ta : Fin 2 → ℕ) (hn : 1 ≤ n) (hs : WP.Stable g n)
    (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) (j k : ℕ) (hj : 0 < j) (hk : 0 < k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k) :
    nestedPrintedIntegral F g n k1 k2 tg ta R S hR hS j k hj hk f q =
      originalOrderedCoefficientIntegral F g n k1 k2 tg ta R S hR hS j k hj hk f q := by
  unfold nestedPrintedIntegral originalOrderedCoefficientIntegral
  apply congrArg₂ (fun a b : ℝ => a + b)
  · apply tsum_congr
    intro p
    exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
      printed_signed_exterior_eq_orderedCoefficient W0 S0 F hF p g n tg ta x
        R S hR hS j k hj hk f q hn hs)
  · apply tsum_congr
    intro p
    exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
      printed_signed_empty_coefficient_density F p g n hn hs tg ta x R S hR hS j k hj hk f q)

open WP.V5.Stage1.PairTypedWP in
/-- The actual ordered signed WP expectation is the paper coefficient
integral. A single original bordered kernel is chosen before all windows,
tests and types. The original supporting pieces are supplied once for all
tests, and both physical coefficient densities are integrable. -/
theorem actual_ordered_signed_pair_expectation_coefficient :
    ∃ (support : ∀ (g n : ℕ) (X : G.Moduli g n (fun _ => 0)),
        ShortSupportingPieceGeometry.SupportingPieceClassics (A.model g n X) (hc g n X))
      (F : FibreFamily G),
      (∀ (g n : ℕ) (st : WP.Stable g n) (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i)
        (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j)
        (rho : MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
        F g n st L hL R hR j hj f ((S0.typeSource g n st).toOriginal L hL (toModuli rho)) =
          signedFibre (representedCoreGroup (W0.typeData g n st).referencePeripheral L rho)
            R j (extendWindowTest f.val)) ∧
      ∀ (_T : MulticurveTopology.{u,v,w,z} G H) (g n : ℕ) (_hn : 1 ≤ n)
        (hs : WP.Stable g n) (_h11 : (g,n) ≠ (1,1)) (_h20 : (g,n) ≠ (2,0))
        (k1 k2 : ℕ) (tg ta : Fin 2 → ℕ)
        (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) (j k : ℕ) (hj : 0 < j) (hk : 0 < k)
        (f : BorelWindowTest R j) (q : BorelWindowTest S k),
      let K := fun X => physicalTypedSignedPairSum (A.model g n X) (hc g n X)
        (SB.regularity g n hs X) (WP.V5.Stage1.CoherentLift.chosenWPLift W0 g n hs X)
        (sourceCuspEquivAtWPLift W0 g n hs X) (support g n X) k1 k2 tg ta R S j k
        (extendWindowTest f.val) (extendWindowTest q.val)
      Integrable K (wpProbability G g n) ∧
      (∀ p : SlotPattern (k1+k2), Integrable (fun x : PositiveLengths (Fintype.card p.Edge) =>
        orderedExteriorCoefficient F p g n tg ta x R S hR hS j k hj hk f q) positiveLengthMeasure) ∧
      (∀ p : EmptyPatternIndex (k1+k2),
        Integrable (fun x : PositiveLengths (Fintype.card (EmptyPair p.val)) =>
          orderedEmptyCoefficient F p g n tg ta x R S hR hS j k hj hk f q) positiveLengthMeasure) ∧
      (∫ X, K X ∂wpProbability G g n) =
        originalOrderedCoefficientIntegral F g n k1 k2 tg ta R S hR hS j k hj hk f q := by
  obtain ⟨F, hRep, hAll⟩ := exists_actual_fixed_types_nested_signed_probability.{u,v,w,z} W0 S0
  refine ⟨(fun g n X => WP.V5.Stage1.FinitePrimitive.originalSupportingPieces
    (A.model g n X) (hc g n X)
    (WP.V5.Stage1.CoherentLift.chosenSourceLift (A.model g n X).surface)), F, hRep, ?_⟩
  intro T g n hn hs h11 h20 k1 k2 tg ta R S hR hS j k hj hk f q
  obtain ⟨hSrc, _, hExt, hEmpty, hEq⟩ := hAll T g n hs h11 h20 k1 k2 tg ta
    R S hR hS j k hj hk f q
  refine ⟨hSrc, ?_, ?_, hEq.trans
    (nestedPrintedIntegral_eq_originalOrderedCoefficientIntegral W0 S0 F hRep
      g n k1 k2 tg ta hn hs R S hR hS j k hj hk f q)⟩
  · intro p
    apply (hExt p).congr
    exact Filter.Eventually.of_forall fun x =>
      printed_signed_exterior_eq_orderedCoefficient W0 S0 F hRep p g n tg ta x
        R S hR hS j k hj hk f q hn hs
  · intro p
    apply (hEmpty p).congr
    exact Filter.Eventually.of_forall fun x =>
      printed_signed_empty_coefficient_density F p g n hn hs tg ta x R S hR hS j k hj hk f q

end WP.V5.Stage1.PairKernelFold
