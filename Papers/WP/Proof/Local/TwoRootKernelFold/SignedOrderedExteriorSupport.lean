import Papers.WP.Proof.Local.TwoRootKernelFold.SignedOrderedProfile
import Papers.WP.Proof.Local.TwoCarrierUncappedHistogram.AE
import Papers.WP.Proof.Local.TwoCarrierTypedWhole.Support
import Papers.WP.Proof.Local.ActualRootIntegralRegularity.Error


/-! The signed printed allocation terms are supported on the common physical length window. -/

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

/-- The exact common physical window is nonnegative for the original test radii. -/
theorem pair_curve_window_nonneg (R S : ℝ) (j k : ℕ) (hR : 0 ≤ R) :
    0 ≤ DisjointSourceWindow.pairCurveWindow R S j k := by
  unfold DisjointSourceWindow.pairCurveWindow
  apply le_max_of_le_left
  positivity

/-- Restricting the physical length measure to a bounded upper box has finite mass. -/
theorem isFiniteMeasure_restrict_physicalBox (e : ℕ) (V : ℝ) :
    IsFiniteMeasure (positiveLengthMeasure.restrict (physicalBox e V)) := by
  have he : MeasurableEmbedding (Subtype.val : PositiveLengths e → (Fin e → ℝ)) :=
    MeasurableEmbedding.subtype_coe (measurableSet_positive_lengths _)
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ, positiveLengthMeasure, he.comap_apply]
  have hs : Subtype.val '' physicalBox e V ⊆ Icc (fun _ : Fin e => (0 : ℝ))
      (fun _ => V) := by
    rintro y ⟨a,ha,rfl⟩
    exact ⟨fun i => (a.property i).le,ha⟩
  exact lt_of_le_of_lt (measure_mono hs) isCompact_Icc.measure_lt_top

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
/-- On the actual common length measure, every original signed exterior
term vanishes beyond the original two-carrier window. The statement
uses no pushforward of an unrelated single-carrier null set. -/
theorem printed_signed_exterior_terms_outside_zero
    (cutTopology : MulticurveTopology.{u,v,w,z} G H)
    (g n k1 k2 : ℕ) (hs : WP.Stable g n) (h11 : (g,n) ≠ (1,1)) (h20 : (g,n) ≠ (2,0))
    (p : SlotPattern (k1+k2)) (tg ta : Fin 2 → ℕ)
    (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) (j k : ℕ) (hj : 0 < j) (hk : 0 < k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k) :
    ∀ᵐ x : PositiveLengths (Fintype.card p.Edge) ∂positiveLengthMeasure,
      (∃ e, DisjointSourceWindow.pairCurveWindow R S j k < x.val e) →
      ∀ t : ExteriorInner n p,
        printedSignedTerm F g n k1 k2 tg ta R S hR hS j k hj hk f q (.inl ⟨p,t⟩) x = 0 := by
  have hNN (t : ExteriorInner n p) (f' : BorelWindowTest R j) (q' : BorelWindowTest S k) :
      ∀ᵐ x : PositiveLengths (Fintype.card p.Edge) ∂positiveLengthMeasure,
        (∃ e, DisjointSourceWindow.pairCurveWindow R S j k < x.val e) →
          printedNNTerm F g n k1 k2 tg ta R S hR hS j k hj hk f' q' (.inl ⟨p,t⟩) x = 0 := by
    have ht := (Finset.mem_finsuppAntidiag'.mp t.2.property).1
    filter_upwards [
      exterior_histogram_guard_ae W0 S0 F hF g hs h11 h20 p (Equiv.refl _) t.1 t.2.val ht
        R S hR hS j k hj hk f' q',
      WP.V5.Stage1.PairTypedWhole.histogram_exterior_outside_zero W0 S0 F hF cutTopology
        g n (DisjointSourceWindow.pairRootCap R S j k) hs h11 h20 R S hR hS j k hj hk f' q' p t.1 t.2.val ht]
      with x hUncap hCut
    intro hout
    simp only [printedNNTerm, hUncap, hCut hout, ite_self, zero_mul, mul_zero]
  have hSigned (t : ExteriorInner n p) :
      ∀ᵐ x : PositiveLengths (Fintype.card p.Edge) ∂positiveLengthMeasure,
        (∃ e, DisjointSourceWindow.pairCurveWindow R S j k < x.val e) →
          printedSignedTerm F g n k1 k2 tg ta R S hR hS j k hj hk f q (.inl ⟨p,t⟩) x = 0 := by
    filter_upwards [hNN t f q, hNN t f (negWindowTest q), hNN t (negWindowTest f) q,
      hNN t (negWindowTest f) (negWindowTest q)] with x h00 h01 h10 h11'
    intro hout
    rw [printed_signed_term_parts W0 S0 F hF g n k1 k2 tg ta R S hR hS j k hj hk f q
      (.inl ⟨p,t⟩) x, h00 hout, h01 hout, h10 hout, h11' hout]
    simp
  filter_upwards [ae_all_iff.mpr hSigned] with x hX
  exact fun hout t => hX t hout

include hF in
/-- Each actual signed profile integral, with any scalar normalization,
equals its integral on the original common physical window. -/
theorem printed_signed_exterior_integral_eq_physical_box
    (cutTopology : MulticurveTopology.{u,v,w,z} G H)
    (g n k1 k2 : ℕ) (hs : WP.Stable g n) (h11 : (g,n) ≠ (1,1)) (h20 : (g,n) ≠ (2,0))
    (p : SlotPattern (k1+k2)) (tg ta : Fin 2 → ℕ)
    (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) (j k : ℕ) (hj : 0 < j) (hk : 0 < k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k)
    (keep : (Fin (Fintype.card (Vertex p)+1) → ℕ) → Prop) (a : ℝ) :
    let V := DisjointSourceWindow.pairCurveWindow R S j k
    let K := fun x : PositiveLengths (Fintype.card p.Edge) =>
      (∑' t : ExteriorInner n p,
        if keep t.1 then
          printedSignedTerm F g n k1 k2 tg ta R S hR hS j k hj hk f q (.inl ⟨p,t⟩) x
        else 0) / a
    (∫ x, K x ∂positiveLengthMeasure) =
      ∫ x, K x ∂(positiveLengthMeasure.restrict (physicalBox (Fintype.card p.Edge) V)) := by
  intro V K
  rw [←integral_indicator (measurableSet_physicalBox _ V)]
  apply integral_congr_ae
  filter_upwards [printed_signed_exterior_terms_outside_zero W0 S0 F hF cutTopology
      g n k1 k2 hs h11 h20 p tg ta R S hR hS j k hj hk f q] with x hX
  by_cases hx : x ∈ physicalBox (Fintype.card p.Edge) V
  · rw [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx]
    have hout : ∃ e, V < x.val e := by
      have hh := not_forall.mp (show ¬ ∀ e, x.val e ≤ V from hx)
      obtain ⟨e,he⟩ := hh
      exact ⟨e, lt_of_not_ge he⟩
    have hz (t : ExteriorInner n p) :
      (if keep t.1 then
        printedSignedTerm F g n k1 k2 tg ta R S hR hS j k hj hk f q (.inl ⟨p,t⟩) x
      else 0) = 0 := by simp only [hX hout t,ite_self]
    simp only [K,hz,tsum_zero,zero_div]

end WP.V5.Stage1.PairKernelFold
