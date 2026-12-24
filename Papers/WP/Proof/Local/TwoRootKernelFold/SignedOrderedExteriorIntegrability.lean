import Papers.WP.Proof.Local.TwoRootKernelFold.SignedOrderedProfile
import Papers.WP.Proof.Local.TwoCarrierTypedOuter.Fubini


/-! Integrability of the original signed exterior series under arbitrary genus masks. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z
open Set MeasureTheory
open scoped Classical ENNReal BigOperators

namespace WP.V5.Stage1.PairKernelFold
open WP.External WP.Critical WP.V5.Local WP.V5.Local.TupleIntegral WP.V5.RawFibre
open WP.External.HyperbolicPacking WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.GenuineChildCut WP.V5.SourceSlotRealization WP.V5.CutEdgeReindex
open WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.PairSourceWeight WP.V5.Stage1.PositivePairSource
open WP.V5.Stage1.PairTypedSigned WP.V5.Stage1.PairTypedOuter WP.V5.Stage1.PairSigned
open WP.V5.Stage1.PairSignedKernel WP.V5.Stage1.RootedGenus WP.V5.Spectral
open WP.V5.ActualSignedFibre WP.V5.ActualCutFibres
open WP.V5.Stage1.RootedProfile WP.V5.Stage1.ClassifiedCoefficient
open WP.V5.Stage1.PairUncappedHist WP.V5.Stage1.JointPositiveKernel
open WP.V5.RootRegularity
open WP.V5.Stage1.ActualBoundaryGraph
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



include hF in
/-- Every genuine genus restriction retains integrability on the full
original positive-length measure by the original absolute allocation series. -/
theorem printed_signed_exterior_filtered_integrable
    (cutTopology : MulticurveTopology.{u,v,w,z} G H)
    (g n k1 k2 : ℕ) (hs : WP.Stable g n) (h11 : (g,n) ≠ (1,1)) (h20 : (g,n) ≠ (2,0))
    (p : SlotPattern (k1+k2)) (tg ta : Fin 2 → ℕ)
    (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) (j k : ℕ) (hj : 0 < j) (hk : 0 < k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k)
    (keep : (Fin (Fintype.card (Vertex p)+1) → ℕ) → Prop) (a : ℝ) :
    Integrable (fun x : PositiveLengths (Fintype.card p.Edge) =>
      (∑' t : ExteriorInner n p,
        if keep t.1 then
          printedSignedTerm F g n k1 k2 tg ta R S hR hS j k hj hk f q (.inl ⟨p,t⟩) x
        else 0) / a) positiveLengthMeasure := by
  let I : ExteriorInner n p → PrintedIndex n k1 k2 := fun t => .inl ⟨p,t⟩
  have hI : Function.Injective I := by
    intro t u htu
    simpa only [I, Sum.inl.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] using htu
  let K (t : ExteriorInner n p) (x : PositiveLengths (Fintype.card p.Edge)) :=
    printedSignedTerm F g n k1 k2 tg ta R S hR hS j k hj hk f q (.inl ⟨p,t⟩) x
  let J (t : ExteriorInner n p) (x : PositiveLengths (Fintype.card p.Edge)) :=
    if keep t.1 then K t x else 0
  have hSigned := actual_signed_integral_series W0 S0 F hF cutTopology
    g n hs h11 h20 k1 k2 tg ta R S hR hS j k hj hk f q
  have hAbs := actual_signed_absolute_L1_series W0 S0 F hF cutTopology
    g n hs h11 h20 k1 k2 tg ta R S hR hS j k hj hk f q
  have hJ (t : ExteriorInner n p) : Integrable (J t) positiveLengthMeasure := by
    by_cases ht : keep t.1
    · simpa only [J, ite_eq_left ht] using hSigned.1 (I t)
    · simp only [J, ite_eq_right ht]
      exact integrable_zero _ ℝ _
  have hJA : (∑' t, ∫⁻ x, ‖J t x‖ₑ ∂positiveLengthMeasure) ≠ ⊤ := by
    apply ne_top_of_le_ne_top hAbs
    have hJK : (∑' t, ∫⁻ x, ‖J t x‖ₑ ∂positiveLengthMeasure) ≤
        ∑' t, ∫⁻ x, ‖K t x‖ₑ ∂positiveLengthMeasure := by
      apply ENNReal.tsum_le_tsum
      intro t
      apply lintegral_mono
      intro x
      by_cases ht : keep t.1
      · simp only [J, ite_eq_left ht, le_refl]
      · simp only [J, ite_eq_right ht, enorm_zero, zero_le]
    exact hJK.trans (ENNReal.tsum_comp_le_tsum_of_injective hI
      (fun i : PrintedIndex n k1 k2 => ∫⁻ x,
        ‖printedSignedTerm F g n k1 k2 tg ta R S hR hS j k hj hk f q i x‖ₑ ∂positiveLengthMeasure))
  exact (integrable_internal_series positiveLengthMeasure J hJ hJA).div_const a

end WP.V5.Stage1.PairKernelFold
