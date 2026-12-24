import Papers.WP.Proof.Local.TwoCarrierTypedOuter.PhysicalBudget
import Papers.WP.Proof.Local.TwoRootKernelFold.SignedOrderedFinitePatterns

/-! Dense cutoff limit of the original full signed pair expectation. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z

open Set MeasureTheory Filter
open scoped Classical ENNReal BigOperators _root_.Topology

namespace WP.V5.Stage1.PairTypedOuter
open WP.External WP.Critical WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.RawFibre WP.V5.ActualSignedFibre WP.V5.ActualCutFibres
open WP.V5.GenuineChildCut WP.V5.SourceSlotRealization
open WP.V5.Stage1.PairTypedSigned WP.V5.Stage1.GlobalPairWP WP.V5.Stage1.PairSigned
open WP.V5.Stage1.PairKernelFold WP.V5.Stage1.DisjointSourceWindow

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hcA : CompleteAmbient A} {SB : SourceBundle A hcA}
  (W0 : ClassicalWPSource SB) (S0 : ClassicalBorderedSlices W0)

/-- The dense limit of the original signed disjoint carrier expectation sums
over the single finite physical budget. The exact leading allocation sum in
the printed formula has this same limit. The fibre family is constructed on
the original bordered WP source and works for both independent tests. -/
theorem exists_original_signed_disjoint_all_types_dense_limit :
    ∃ F : FibreFamily G,
      (∀ (g n : ℕ) (st : WP.Stable g n) (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i)
        (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j)
        (rho : MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
        F g n st L hL R hR j hj f ((S0.typeSource g n st).toOriginal L hL (toModuli rho)) =
          signedFibre (representedCoreGroup (W0.typeData g n st).referencePeripheral L rho)
            R j (extendWindowTest f.val)) ∧
      ∀ (_T : MulticurveTopology.{u,v,w,z} G H) (gs ns : ℕ → ℕ)
        (hs : ∀ i, WP.Stable (gs i) (ns i))
        (_hg : Tendsto gs atTop atTop)
        (_hd : Tendsto (fun i => (ns i : ℝ)/(gs i : ℝ)) atTop atTop)
        (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) (j k : ℕ) (hj : 0 < j) (hk : 0 < k)
        (f : BorelWindowTest R j) (q : BorelWindowTest S k),
        let B := orderedPhysicalTypeBox (pairRootCap R S j k)
        let L := ∑ t ∈ B, ∑ p : SlotPattern (t.1+t.2.1),
          criticalSignedOrderedPattern F p t.2.2.1 t.2.2.2 R S hR hS j k hj hk f q
        Tendsto (fun i =>
          (∫ X, originalSignedDisjointPairSum (SB := SB) A hcA (hs i) R S j k
            (extendWindowTest f.val) (extendWindowTest q.val) X
            ∂wpProbability G (gs i) (ns i)) / (ns i : ℝ)^2) atTop (𝓝 L) ∧
        Tendsto (fun i =>
          (∑ t ∈ B, ∑ p : SlotPattern (t.1+t.2.1),
            signedOrderedPatternIntegral F true p (gs i) (ns i) t.2.2.1 t.2.2.2
              R S hR hS j k hj hk f q) / (ns i : ℝ)^2) atTop (𝓝 L) := by
  obtain ⟨F,hF,hFixed⟩ := exists_actual_fixed_types_nested_signed_probability W0 S0
  refine ⟨F,hF,?_⟩
  intro T gs ns hs hg hd R S hR hS j k hj hk f q B L
  have hEach (t : OrderedPairType) :=
    actual_signed_ordered_fixed_types_dense_limit W0 S0 F hF T t.1 t.2.1 t.2.2.1 t.2.2.2
      gs ns hg hd R S hR hS j k hj hk f q
  constructor
  · have hLimit := tendsto_finsetSum B (fun t _ => (hEach t).1)
    apply hLimit.congr'
    filter_upwards [hg.eventually_ge_atTop 3] with i hi
    have h11 : (gs i,ns i) ≠ (1,1) := by
      intro he
      have hh := congrArg Prod.fst he
      dsimp only at hh
      omega
    have h20 : (gs i,ns i) ≠ (2,0) := by
      intro he
      have hh := congrArg Prod.fst he
      dsimp only at hh
      omega
    obtain ⟨_,_,hAll⟩ := original_signed_disjoint_all_type_expectations W0 S0 T
      (gs i) (ns i) (hs i) h11 h20 R S hR hS j k hj hk f q
    dsimp only at hAll
    rw [hAll, ← Finset.sum_div]
    congr 1
    rw [tsum_eq_sum (s := B) (fun t ht => by
      simp only [original_typed_signed_zero_off_physical_budget (SB := SB) (hs i)
        (sourceCuspEquiv W0 (gs i) (ns i) (hs i)) R S hR hS j k f q t ht,integral_zero])]
    apply Finset.sum_congr rfl
    intro t _
    exact ((hFixed T (gs i) (ns i) (hs i) h11 h20 t.1 t.2.1 t.2.2.1 t.2.2.2
      R S hR hS j k hj hk f q).2.2.2.2).symm
  · simpa only [Finset.sum_div] using tendsto_finsetSum B (fun t _ => (hEach t).2)

/-- The original signed dense limit with the supporting family supplied by the proof. -/
theorem exists_original_signed_disjoint_all_types_dense_limit_with_support :
    ∃ (support : ∀ (g n : ℕ) (X : G.Moduli g n (fun _ => 0)),
        WP.External.ShortSupportingPieceGeometry.SupportingPieceClassics (A.model g n X) (hcA g n X))
      (F : FibreFamily G),
      (∀ (g n : ℕ) (st : WP.Stable g n) (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i)
        (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j)
        (rho : MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
        F g n st L hL R hR j hj f ((S0.typeSource g n st).toOriginal L hL (toModuli rho)) =
          signedFibre (representedCoreGroup (W0.typeData g n st).referencePeripheral L rho)
            R j (extendWindowTest f.val)) ∧
      ∀ (_T : MulticurveTopology.{u,v,w,z} G H) (gs ns : ℕ → ℕ)
        (hs : ∀ i, WP.Stable (gs i) (ns i))
        (_hg : Tendsto gs atTop atTop)
        (_hd : Tendsto (fun i => (ns i : ℝ)/(gs i : ℝ)) atTop atTop)
        (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) (j k : ℕ) (hj : 0 < j) (hk : 0 < k)
        (f : BorelWindowTest R j) (q : BorelWindowTest S k),
        let B := orderedPhysicalTypeBox (pairRootCap R S j k)
        let L := ∑ t ∈ B, ∑ p : SlotPattern (t.1+t.2.1),
          criticalSignedOrderedPattern F p t.2.2.1 t.2.2.2 R S hR hS j k hj hk f q
        Tendsto (fun i =>
          (∫ X, physicalSignedPairSum (A.model (gs i) (ns i) X) (hcA (gs i) (ns i) X)
            (SB.regularity (gs i) (ns i) (hs i) X) (support (gs i) (ns i) X)
            R S j k (extendWindowTest f.val) (extendWindowTest q.val)
            ∂wpProbability G (gs i) (ns i)) / (ns i : ℝ)^2) atTop (𝓝 L) ∧
        Tendsto (fun i =>
          (∑ t ∈ B, ∑ p : SlotPattern (t.1+t.2.1),
            signedOrderedPatternIntegral F true p (gs i) (ns i) t.2.2.1 t.2.2.2
              R S hR hS j k hj hk f q) / (ns i : ℝ)^2) atTop (𝓝 L) := by
  obtain ⟨F, hRep, hLimit⟩ := exists_original_signed_disjoint_all_types_dense_limit.{u,v,w,z} W0 S0
  exact ⟨(fun g n X => WP.V5.Stage1.FinitePrimitive.originalSupportingPieces (A.model g n X)
    (hcA g n X) (WP.V5.Stage1.CoherentLift.chosenSourceLift (A.model g n X).surface)), F, hRep, hLimit⟩

end WP.V5.Stage1.PairTypedOuter
