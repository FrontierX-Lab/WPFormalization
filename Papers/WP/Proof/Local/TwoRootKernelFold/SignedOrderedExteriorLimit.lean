import Papers.WP.Proof.Local.TwoRootKernelFold.SignedOrderedEndpointIntegral
import Papers.WP.Proof.Local.TwoRootKernelFold.SignedOrderedExteriorSupport

/-! The original signed exterior limit on the uncut physical length measure. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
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
/-- For fixed genuine rooted types, the signed exterior orbital coefficients
converge after integration on the original full length measure. The limiting
density vanishes almost everywhere on the same complement as the prelimit. -/
theorem actual_printed_signed_exterior_full_integral
    (cutTopology : MulticurveTopology.{u,v,w,z} G H) {k1 k2 : ℕ}
    (p : SlotPattern (k1+k2)) (hConn : (twoRootSkeleton p (Equiv.refl _)).Connected)
    (h d : Fin (Fintype.card (Vertex p)+1) → ℕ)
    (st0 : WP.Stable (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1))
    (st1 : WP.Stable (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2))
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun i => (ns i : ℝ)/(gs i : ℝ)) atTop atTop)
    (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) (j k : ℕ) (hj : 0 < j) (hk : 0 < k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k) :
    let T := twoRootSkeleton p (Equiv.refl _)
    let U : Finset _ := {selectedRoots p 0, selectedRoots p 1}
    let L0 := fun y : PositiveLengths (Fintype.card p.Edge) =>
      firstSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm y)
    let L1 := fun y : PositiveLengths (Fintype.card p.Edge) =>
      secondSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm y)
    let t0 := fun y => sourceWPIntegral F (h (selectedRoots p 0)) (d (selectedRoots p 0)) k1 st0
      (L0 y).val (L0 y).property R hR j hj f /
        wpVolume G (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1)
          (carrierBoundaryLengths (d (selectedRoots p 0)) (L0 y).val)
    let t1 := fun y => sourceWPIntegral F (h (selectedRoots p 1)) (d (selectedRoots p 1)) k2 st1
      (L1 y).val (L1 y).property S hS k hk q /
        wpVolume G (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2)
          (carrierBoundaryLengths (d (selectedRoots p 1)) (L1 y).val)
    let weight := fun y => ((∏ e,y.val e) / ((k1.factorial : ℝ)*(k2.factorial : ℝ))) *
      (t0 y * t1 y)
    Tendsto (fun i =>
      ∫ y : PositiveLengths (Fintype.card p.Edge),
        (∑' t : ExteriorInner (ns i) p,
          printedSignedTerm F (gs i) (ns i) k1 k2 (h ∘ selectedRoots p) (d ∘ selectedRoots p)
            R S hR hS j k hj hk f q (.inl ⟨p,t⟩) y) / (ns i : ℝ)^2 ∂positiveLengthMeasure)
      atTop (𝓝 (∫ y, weight y * criticalModel P G T U h d y.val ∂positiveLengthMeasure)) := by
  intro T U L0 L1 t0 t1 weight
  let V := DisjointSourceWindow.pairCurveWindow R S j k
  have hV : 0 ≤ V := pair_curve_window_nonneg R S j k hR
  let box := physicalBox (Fintype.card p.Edge) V
  set K := fun i (y : PositiveLengths (Fintype.card p.Edge)) =>
    (∑' t : ExteriorInner (ns i) p,
      printedSignedTerm F (gs i) (ns i) k1 k2 (h ∘ selectedRoots p) (d ∘ selectedRoots p)
        R S hR hS j k hj hk f q (.inl ⟨p,t⟩) y) / (ns i : ℝ)^2
  set J := fun y : PositiveLengths (Fintype.card p.Edge) =>
    weight y * criticalModel P G T U h d y.val
  have hgood := hg.eventually_ge_atTop 3
  have hs (i : ℕ) (hi : 3 ≤ gs i) : WP.Stable (gs i) (ns i) := by unfold WP.Stable; omega
  have h11 (i : ℕ) (hi : 3 ≤ gs i) : (gs i,ns i) ≠ (1,1) := by
    intro e
    have he := congrArg Prod.fst e
    dsimp only at he
    omega
  have h20 (i : ℕ) (hi : 3 ≤ gs i) : (gs i,ns i) ≠ (2,0) := by
    intro e
    have he := congrArg Prod.fst e
    dsimp only at he
    omega
  have hOutside (i : ℕ) :
      ∀ᵐ y : PositiveLengths (Fintype.card p.Edge) ∂positiveLengthMeasure,
        3 ≤ gs i → (∃ e, V < y.val e) → K i y = 0 := by
    by_cases hi : 3 ≤ gs i
    · filter_upwards [printed_signed_exterior_terms_outside_zero W0 S0 F hF cutTopology
        (gs i) (ns i) k1 k2 (hs i hi) (h11 i hi) (h20 i hi) p
        (h ∘ selectedRoots p) (d ∘ selectedRoots p) R S hR hS j k hj hk f q]
        with y hy
      intro _ hout
      simp only [K, hy hout, tsum_zero, zero_div]
    · exact .of_forall fun _ hg _ => (hi hg).elim
  have hJ : (∫ y, J y ∂positiveLengthMeasure) =
      ∫ y, J y ∂(positiveLengthMeasure.restrict box) := by
    rw [← integral_indicator (measurableSet_physicalBox _ V)]
    apply integral_congr_ae
    filter_upwards [ae_all_iff.mpr hOutside] with y hy
    by_cases hmem : y ∈ box
    · rw [Set.indicator_of_mem hmem]
    · rw [Set.indicator_of_notMem hmem]
      have hout : ∃ e, V < y.val e := by
        obtain ⟨e,he⟩ := not_forall.mp (show ¬ ∀ e, y.val e ≤ V from hmem)
        exact ⟨e,lt_of_not_ge he⟩
      let L := ∑ e, y.val e
      have hL : 0 ≤ L := Finset.sum_nonneg fun e _ => (y.property e).le
      have hyL (e : Fin (Fintype.card p.Edge)) : y.val e ∈ Icc 0 L :=
        ⟨(y.property e).le,
          Finset.single_le_sum (fun a _ => (y.property a).le) (Finset.mem_univ e)⟩
      have hAt : Tendsto (fun i => K i y) atTop (𝓝 (J y)) :=
        (actual_printed_signed_exterior_dense_uniform W0 S0 F hF p hConn h d st0 st1
          gs ns hg hd L hL R S hR hS j k hj hk f q).tendsto_at hyL
      have hZero : Tendsto (fun i => K i y) atTop (𝓝 (0 : ℝ)) :=
        tendsto_const_nhds.congr' (hgood.mono fun i hi => (hy i hi hout).symm)
      exact tendsto_nhds_unique hAt hZero
  change Tendsto (fun i => ∫ y, K i y ∂positiveLengthMeasure) atTop
    (𝓝 (∫ y, J y ∂positiveLengthMeasure))
  rw [hJ]
  apply (actual_printed_signed_exterior_dense_integral W0 S0 F hF cutTopology
    p hConn h d st0 st1 gs ns hg hd V hV R S hR hS j k hj hk f q).congr'
  filter_upwards [hgood] with i hi
  symm
  simpa only [ite_true] using
    (printed_signed_exterior_integral_eq_physical_box W0 S0 F hF cutTopology
      (gs i) (ns i) k1 k2 (hs i hi) (h11 i hi) (h20 i hi) p
      (h ∘ selectedRoots p) (d ∘ selectedRoots p) R S hR hS j k hj hk f q
      (fun _ => True) ((ns i : ℝ)^2))

end WP.V5.Stage1.PairKernelFold
