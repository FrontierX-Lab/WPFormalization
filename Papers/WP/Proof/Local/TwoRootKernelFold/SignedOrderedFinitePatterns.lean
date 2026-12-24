import Papers.WP.Proof.Local.TwoRootKernelFold.SignedOrderedLeadingIntegral
import Papers.WP.Proof.Local.TwoRootKernelFold.OrderedEndpointEmpty

/-! Summing the original signed dense endpoint over the entire finite pattern family. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z
open Set MeasureTheory Filter
open scoped Classical ENNReal BigOperators _root_.Topology

namespace WP.V5.Stage1.PairKernelFold
open WP.External WP.Critical WP.V5.Local WP.V5.Local.TupleIntegral WP.V5.RawFibre
open WP.External.HyperbolicPacking WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.GenuineChildCut WP.V5.SourceSlotRealization WP.V5.CutEdgeReindex
open WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.PairSourceWeight WP.V5.Stage1.PositivePairSource
open WP.V5.Stage1.PairTypedSigned WP.V5.Stage1.PairTypedOuter WP.V5.Stage1.PairSigned
open WP.V5.Stage1.PairSignedKernel WP.V5.Stage1.RootedGenus WP.V5.Spectral
open WP.V5.ActualSignedFibre WP.V5.ActualCutFibres
open WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.SkeletonSeries WP.Task2.CoefficientsWindows
open WP.V5.Local.SphereFamily WP.V5.Stage1.PairKernelLimit WP.V5.RootRegularity
open WP.V5.Stage1.ProfileNonleading WP.V5.Stage1.PairTypedEdges WP.V5.Stage1.FullJointMatching
open WP.V5.Stage1.PairHistogram WP.V5.Stage1.JointPositiveKernel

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

/-- Extend the two fixed physical coordinates to the vertex array. Only the two
root values enter the genus or cusp restrictions. -/
def orderedRootData {k1 k2 : ℕ} (p : SlotPattern (k1+k2)) (a : Fin 2 → ℕ) :
    Fin (Fintype.card (Vertex p)+1) → ℕ :=
  fun v => if v = selectedRoots p 0 then a 0 else a 1

@[simp] theorem orderedRootData_comp {k1 k2 : ℕ} (p : SlotPattern (k1+k2)) (a : Fin 2 → ℕ) :
    orderedRootData p a ∘ selectedRoots p = a := by
  funext i
  fin_cases i
  · simp [orderedRootData]
  · have hn : selectedRoots p 1 ≠ selectedRoots p 0 :=
      fun he => (by decide : (1 : Fin 2) ≠ 0) (selectedRoots_injective p he)
    change (if selectedRoots p 1 = selectedRoots p 0 then a 0 else a 1) = a 1
    exact ite_eq_right hn

/-- The printed endpoint integral for an individual ordered physical pattern. -/
def criticalSignedOrderedPattern {k1 k2 : ℕ} (p : SlotPattern (k1+k2))
    (tg ta : Fin 2 → ℕ)
    (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) (j k : ℕ) (hj : 0 < j) (hk : 0 < k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k) : ℝ :=
  let h := orderedRootData p tg
  let d := orderedRootData p ta
  let g0 := h (selectedRoots p 0)
  let g1 := h (selectedRoots p 1)
  let a0 := d (selectedRoots p 0)
  let a1 := d (selectedRoots p 1)
  if st : WP.Stable g0 (a0+k1) ∧ WP.Stable g1 (a1+k2) ∧
      (twoRootSkeleton p (Equiv.refl _)).Connected then
    let T := twoRootSkeleton p (Equiv.refl _)
    let U : Finset _ := {selectedRoots p 0, selectedRoots p 1}
    let L0 := fun y : PositiveLengths (Fintype.card p.Edge) =>
      firstSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm y)
    let L1 := fun y : PositiveLengths (Fintype.card p.Edge) =>
      secondSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm y)
    let t0 := fun y => sourceWPIntegral F g0 a0 k1 st.1
      (L0 y).val (L0 y).property R hR j hj f /
        wpVolume G g0 (a0+k1) (carrierBoundaryLengths a0 (L0 y).val)
    let t1 := fun y => sourceWPIntegral F g1 a1 k2 st.2.1
      (L1 y).val (L1 y).property S hS k hk q /
        wpVolume G g1 (a1+k2) (carrierBoundaryLengths a1 (L1 y).val)
    ∫ y, (((∏ e,y.val e) / ((k1.factorial : ℝ)*(k2.factorial : ℝ))) * (t0 y*t1 y)) *
      criticalModel P G T U h d y.val ∂positiveLengthMeasure
  else 0

/-- The original exterior series, with the optional exact intrinsic leading allocation restriction. -/
def signedOrderedPatternIntegral {k1 k2 : ℕ} (leadingOnly : Bool) (p : SlotPattern (k1+k2))
    (g n : ℕ) (tg ta : Fin 2 → ℕ)
    (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) (j k : ℕ) (hj : 0 < j) (hk : 0 < k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k) : ℝ :=
  let T := twoRootSkeleton p (Equiv.refl _)
  let U : Finset _ := {selectedRoots p 0, selectedRoots p 1}
  ∫ y : PositiveLengths (Fintype.card p.Edge), ∑' t : ExteriorInner n p,
    if leadingOnly = false ∨ OriginalLeading T U (orderedRootData p tg) t.1 then
      printedSignedTerm F g n k1 k2 tg ta R S hR hS j k hj hk f q (.inl ⟨p,t⟩) y
    else 0 ∂positiveLengthMeasure

include hF in
/-- Both the full and the leading-only original physical pattern integral have
the same dense endpoint. An unstable or disconnected pattern vanishes exactly. -/
theorem actual_signed_ordered_pattern_dense_limit {k1 k2 : ℕ}
    (cutTopology : MulticurveTopology.{u,v,w,z} G H)
    (leadingOnly : Bool) (p : SlotPattern (k1+k2)) (tg ta : Fin 2 → ℕ)
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun i => (ns i : ℝ)/(gs i : ℝ)) atTop atTop)
    (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) (j k : ℕ) (hj : 0 < j) (hk : 0 < k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k) :
    Tendsto (fun i => signedOrderedPatternIntegral F leadingOnly p (gs i) (ns i) tg ta
      R S hR hS j k hj hk f q / (ns i : ℝ)^2)
      atTop (𝓝 (criticalSignedOrderedPattern F p tg ta R S hR hS j k hj hk f q)) := by
  let h := orderedRootData p tg
  let d := orderedRootData p ta
  let T := twoRootSkeleton p (Equiv.refl _)
  have hh : h ∘ selectedRoots p = tg := orderedRootData_comp p tg
  have hD : d ∘ selectedRoots p = ta := orderedRootData_comp p ta
  have hh0 : h (selectedRoots p 0) = tg 0 := congrFun hh 0
  have hh1 : h (selectedRoots p 1) = tg 1 := congrFun hh 1
  have hd0 : d (selectedRoots p 0) = ta 0 := congrFun hD 0
  have hd1 : d (selectedRoots p 1) = ta 1 := congrFun hD 1
  by_cases st : WP.Stable (tg 0) (ta 0+k1) ∧ WP.Stable (tg 1) (ta 1+k2) ∧ T.Connected
  · have s0 : WP.Stable (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1) := by
      rw [hh0,hd0]
      exact st.1
    have s1 : WP.Stable (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2) := by
      rw [hh1,hd1]
      exact st.2.1
    have hlim := actual_printed_signed_exterior_full_integral W0 S0 F hF cutTopology
      p st.2.2 h d s0 s1 gs ns hg hd R S hR hS j k hj hk f q
    have hlead := (actual_printed_signed_leading_exterior_dense_integral W0 S0 F hF cutTopology
      p st.2.2 h d s0 s1 gs ns hg hd R S hR hS j k hj hk f q).2
    dsimp only at hlim hlead
    rw [hh,hD] at hlim hlead
    have hst : WP.Stable (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1) ∧
        WP.Stable (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2) ∧ T.Connected :=
      ⟨s0,s1,st.2.2⟩
    unfold criticalSignedOrderedPattern
    dsimp only
    rw [dite_eq_left hst]
    cases leadingOnly
    · simp only [signedOrderedPatternIntegral,true_or,ite_true,← integral_div]
      exact hlim
    · simp only [signedOrderedPatternIntegral,Bool.true_eq_false,false_or,← integral_div]
      exact hlead
  · have hzero (g n : ℕ) (t : ExteriorInner n p) (y : PositiveLengths (Fintype.card p.Edge)) :
        printedSignedTerm F g n k1 k2 tg ta R S hR hS j k hj hk f q (.inl ⟨p,t⟩) y = 0 := by
      have hGuard :
          ¬ (ExteriorTypes p t.1 t.2.val tg ta ∧ (∀ v,WP.Stable (t.1 v) (T.degree v+t.2.val v)) ∧
          T.Connected ∧ (∑ v,t.1 v)+Fintype.card p.Edge+1=g+(Fintype.card (Vertex p)+1)) := by
        rintro ⟨ht,hs,hconn,_⟩
        apply st
        refine ⟨?_,?_,hconn⟩
        · have hv := hs (selectedRoots p 0)
          rw [(ht 0).1,(ht 0).2] at hv
          simpa only [T,first_degree,Nat.add_comm] using hv
        · have hv := hs (selectedRoots p 1)
          rw [(ht 1).1,(ht 1).2] at hv
          simpa only [T,second_degree,Nat.add_comm] using hv
      dsimp only [T] at hGuard
      simp only [printedSignedTerm]
      rw [ite_eq_right hGuard,zero_mul,mul_zero]
    have hst : ¬ (WP.Stable (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1) ∧
        WP.Stable (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2) ∧ T.Connected) := by
      rwa [hh0,hh1,hd0,hd1]
    unfold criticalSignedOrderedPattern
    dsimp only
    rw [dite_eq_right hst]
    simpa only [signedOrderedPatternIntegral,hzero,
      ite_self,tsum_zero,integral_zero,zero_div] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))

include hF in
/-- All patterns at the given physical types are included, and the original
empty-exterior sector vanishes at diverging genus. -/
theorem actual_signed_ordered_fixed_types_dense_limit
    (cutTopology : MulticurveTopology.{u,v,w,z} G H)
    (k1 k2 : ℕ) (tg ta : Fin 2 → ℕ)
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun i => (ns i : ℝ)/(gs i : ℝ)) atTop atTop)
    (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) (j k : ℕ) (hj : 0 < j) (hk : 0 < k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k) :
    let L := ∑ p : SlotPattern (k1+k2), criticalSignedOrderedPattern F p tg ta R S hR hS j k hj hk f q
    Tendsto (fun i => nestedPrintedIntegral F (gs i) (ns i) k1 k2 tg ta R S hR hS j k hj hk f q /
      (ns i : ℝ)^2) atTop (𝓝 L) ∧
    Tendsto (fun i => (∑ p : SlotPattern (k1+k2),
      signedOrderedPatternIntegral F true p (gs i) (ns i) tg ta R S hR hS j k hj hk f q) /
      (ns i : ℝ)^2) atTop (𝓝 L) := by
  intro L
  have h (leadingOnly : Bool) := tendsto_finsetSum (Finset.univ : Finset (SlotPattern (k1+k2)))
    (fun p _ => actual_signed_ordered_pattern_dense_limit W0 S0 F hF cutTopology leadingOnly p tg ta
      gs ns hg hd R S hR hS j k hj hk f q)
  constructor
  · apply (h false).congr'
    filter_upwards [original_empty_ordered_series_eventually_zero F k1 k2 tg ta gs ns hg
      R S hR hS j k hj hk f q] with i hi
    simp only [nestedPrintedIntegral,tsum_fintype,hi,integral_zero,Finset.sum_const_zero,add_zero,
      signedOrderedPatternIntegral,true_or,ite_true,Finset.sum_div]
  · simpa only [Finset.sum_div] using h true

end WP.V5.Stage1.PairKernelFold
