import Papers.WP.Proof.Local.TwoRootKernelFold.SignedOrderedProfileBound
import Papers.WP.Proof.Local.TwoRootKernelFold.SignedOrderedExteriorSupport

/-! Integrated endpoint bound on the original full pair length measure. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z
open Set MeasureTheory Filter
open scoped Classical ENNReal BigOperators Topology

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
open WP.V5.RootRegularity
open WP.V5.Local.SphereFamily WP.V5.Stage1.PairKernelLimit
open WP.RandomGeometry WP.V5.DenseTwoCarrier WP.V5.Stage1.CarrierCut
open WP.V5.Stage1.ClassifiedCoefficient WP.V5.Stage1.RootedProfile WP.V5.Stage1.ActualBoundaryGraph
open WP.V5.Stage1.JointPositiveKernel WP.V5.Stage1.PairHistogram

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
/-- The printed rescaled bound for each genuine signed stable profile after
integration on the unrestricted original physical length measure. The
common finite window and its mass are supplied by the original support. -/
theorem actual_signed_ordered_profile_endpoint_integral_bound {k1 k2 u₀ v₀ w₀ : ℕ}
    (cutTopology : MulticurveTopology.{u,v,w,z} G H)
    (p : SlotPattern (k1+k2))
    (hConn : (twoRootSkeleton p (Equiv.refl _)).Connected)
    (h d : Fin (Fintype.card (Vertex p)+1) → ℕ)
    (st0 : WP.Stable (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1))
    (st1 : WP.Stable (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2))
    (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) (j k : ℕ) (hj : 0 < j) (hk : 0 < k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k)
    (e : Fin (Finset.univ \
      ({selectedRoots p 0,selectedRoots p 1} : Finset (Fin (Fintype.card (Vertex p)+1)))).card ≃
        Fin (u₀+v₀+w₀))
    (hCaps : capDegreesOf (twoRootSkeleton p (Equiv.refl _))
      {selectedRoots p 0,selectedRoots p 1} e = capDegrees u₀ v₀)
    (hw : 1 ≤ w₀) :
    let T := twoRootSkeleton p (Equiv.refl _)
    let U : Finset _ := {selectedRoots p 0, selectedRoots p 1}
    let D := genusDeficit (Fintype.card p.Edge) (Fintype.card (Vertex p)+1) U h
    let H₀ := ∑ i ∈ U, h i
    let kSlots := carrierSlots T.emptyCuspData U
    let seams := (T.emptyCuspData.internalEdges U).card
    ∃ C M x₀ : ℝ, 0 < C ∧ 0 < M ∧ 0 < x₀ ∧ x₀ < xCritical ∧
      ∀ (g n : ℕ), graphGenusThreshold H₀ kSlots seams u₀ v₀ w₀ U.card ≤ g →
        (∑ i ∈ U,d i) ≤ n → M ≤ min (2*(g:ℝ)-1) ((n-1:ℕ):ℝ) →
        primitiveSaddleX g n ∈ Ioo x₀ xCritical →
          |∫ x : PositiveLengths (Fintype.card p.Edge), (∑' a : ExteriorInner n p,
            if outsideGenus U a.1 ∈ actualProfileAllocations T U e (g-D) then
              printedSignedTerm F g n k1 k2 (h ∘ selectedRoots p) (d ∘ selectedRoots p)
                R S hR hS j k hj hk f q (.inl ⟨p,a⟩) x
            else 0) / (n:ℝ)^2 ∂positiveLengthMeasure| ≤
            C*(g:ℝ)^(3-2*(H₀:ℤ)-(kSlots:ℤ)+(u₀:ℤ)-(w₀:ℤ)) *
              Real.rpow (1-primitiveSaddleX g n/xCritical)
                ((5*(H₀:ℝ)+3*((kSlots:ℝ)-(u₀:ℝ)-2)- (seams:ℝ) - (v₀:ℝ))/2) := by
  intro T U D H₀ kSlots seams
  let V := DisjointSourceWindow.pairCurveWindow R S j k
  have hV : 0 ≤ V := pair_curve_window_nonneg R S j k hR
  let box := physicalBox (Fintype.card p.Edge) V
  let μ := positiveLengthMeasure.restrict box
  have hbox : MeasurableSet box := measurableSet_physicalBox _ V
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict_physicalBox _ V
  obtain ⟨C,M,x₀,hC,hM,hx₀,hx₀c,hBound⟩ :=
    actual_signed_ordered_profile_endpoint_bound W0 S0 F hF p hConn h d st0 st1
      V hV R S hR hS j k hj hk f q e hCaps hw
  have hMass : 0 ≤ μ.real univ := by positivity
  refine ⟨C*(μ.real univ+1),max M 5,x₀,by positivity,lt_max_of_lt_right (by norm_num),hx₀,hx₀c,?_⟩
  intro g n hg hn hSize hx
  have h5 := (le_max_right M (5:ℝ)).trans (hSize.trans (min_le_left _ _))
  have hg3 : 3 ≤ g := by exact_mod_cast (show (3:ℝ) ≤ g by linarith only [h5])
  have hs : WP.Stable g n := by unfold WP.Stable; omega
  have h11 : (g,n) ≠ (1,1) := by
    intro h
    have := congrArg Prod.fst h
    dsimp only at this
    omega
  have h20 : (g,n) ≠ (2,0) := by
    intro h
    have := congrArg Prod.fst h
    dsimp only at this
    omega
  let keep (a : Fin (Fintype.card (Vertex p)+1) → ℕ) :=
    outsideGenus U a ∈ actualProfileAllocations T U e (g-D)
  let K (x : PositiveLengths (Fintype.card p.Edge)) :=
    (∑' a : ExteriorInner n p,
      if keep a.1 then printedSignedTerm F g n k1 k2 (h ∘ selectedRoots p) (d ∘ selectedRoots p)
        R S hR hS j k hj hk f q (.inl ⟨p,a⟩) x
      else 0) / (n:ℝ)^2
  let Rg : ℝ := (g:ℝ)^(3-2*(H₀:ℤ)-(kSlots:ℤ)+(u₀:ℤ)-(w₀:ℤ)) *
    Real.rpow (1-primitiveSaddleX g n/xCritical)
      ((5*(H₀:ℝ)+3*((kSlots:ℝ)-(u₀:ℝ)-2)- (seams:ℝ) - (v₀:ℝ))/2)
  change |∫ x, K x ∂positiveLengthMeasure| ≤ C*(μ.real univ+1) *
    (g:ℝ)^(3-2*(H₀:ℤ)-(kSlots:ℤ)+(u₀:ℤ)-(w₀:ℤ)) *
    Real.rpow (1-primitiveSaddleX g n/xCritical)
      ((5*(H₀:ℝ)+3*((kSlots:ℝ)-(u₀:ℝ)-2)- (seams:ℝ) - (v₀:ℝ))/2)
  let J (x : PositiveLengths (Fintype.card p.Edge)) :=
    (∑' a : ExteriorInner n p,
      @ite ℝ (keep a.1) (Classical.propDecidable _)
        (printedSignedTerm F g n k1 k2 (h ∘ selectedRoots p) (d ∘ selectedRoots p)
          R S hR hS j k hj hk f q (.inl ⟨p,a⟩) x) 0) / (n:ℝ)^2
  have hKJ : K = J := by
    funext x
    unfold K J
    congr 1
    apply tsum_congr
    intro a
    by_cases ha : keep a.1
    · simp only [ite_eq_left ha]
    · simp only [ite_eq_right ha]
  have hReduce : (∫ x, K x ∂positiveLengthMeasure) = ∫ x, K x ∂μ := by
    rw [hKJ]
    exact printed_signed_exterior_integral_eq_physical_box W0 S0 F hF cutTopology
      g n k1 k2 hs h11 h20 p (h ∘ selectedRoots p) (d ∘ selectedRoots p)
      R S hR hS j k hj hk f q keep ((n:ℝ)^2)
  rw [hReduce,← Real.norm_eq_abs]
  have hNonneg : 0 ≤ Rg :=
    mul_nonneg (zpow_nonneg (by exact_mod_cast (Nat.zero_le g)) _)
      (Real.rpow_nonneg (sub_nonneg.mpr
        ((div_le_one Analysis.xCritical_pos_parameter).mpr hx.2.le)) _)
  have hAbs : ∀ᵐ x ∂μ, ‖K x‖ ≤ C*Rg := by
    filter_upwards [ae_restrict_mem (μ := positiveLengthMeasure) hbox] with x hxbox
    have hb := hBound g n hg hn ((le_max_left _ _).trans hSize) hx x
      (fun f => ⟨(x.property f).le,hxbox f⟩)
    simpa only [Real.norm_eq_abs, K, keep, Rg, mul_assoc] using hb
  calc
    _ ≤ (C*Rg)*μ.real univ := norm_integral_le_of_norm_le_const hAbs
    _ ≤ (C*Rg)*(μ.real univ+1) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hC.le hNonneg)
    _ = _ := by unfold Rg; ring

end WP.V5.Stage1.PairKernelFold
