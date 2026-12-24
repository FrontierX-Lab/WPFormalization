import Papers.WP.Proof.Local.TwoRootKernelFold.SignedOrderedSourceEnvelope
import Papers.WP.Proof.Local.TwoRootKernelFold.SignedOrderedProfileIntegral

/-! Integrating the explicit source endpoint envelope on the original length measure. -/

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
open WP.V5.Stage1.JointPositiveKernel WP.V5.Stage1.PairHistogram WP.V5.Stage1.ProfilePower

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
/-- The same explicit stable and Gamma factors bound the signed integral
over all original physical lengths. The finite cutoff is the existing
physical support theorem for the actual carrier fibres. -/
theorem actual_signed_ordered_profile_source_integral_envelope {k1 k2 u₀ v₀ w₀ : ℕ}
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
      {selectedRoots p 0,selectedRoots p 1} e = capDegrees u₀ v₀) :
    let T := twoRootSkeleton p (Equiv.refl _)
    let U : Finset _ := {selectedRoots p 0, selectedRoots p 1}
    let H₀ := ∑ i ∈ U, h i
    let kSlots := carrierSlots T.emptyCuspData U
    let seams := (T.emptyCuspData.internalEdges U).card
    ∃ C M : ℝ, 0 < C ∧ 0 < M ∧
      ∀ (g n : ℕ), graphGenusThreshold H₀ kSlots seams u₀ v₀ w₀ U.card ≤ g →
        (∑ i ∈ U,d i) ≤ n → M ≤ min (2*(g:ℝ)-1) ((n-1:ℕ):ℝ) →
        let s := primitiveSaddleX g n
        |∫ x : PositiveLengths (Fintype.card p.Edge), ∑' a : ExteriorInner n p,
          if outsideGenus U a.1 ∈ actualProfileAllocations T U e
            (g-genusDeficit (Fintype.card p.Edge) (Fintype.card (Vertex p)+1) U h) then
            printedSignedTerm F g n k1 k2 (h ∘ selectedRoots p) (d ∘ selectedRoots p)
              R S hR hS j k hj hk f q (.inl ⟨p,a⟩) x
          else 0 ∂positiveLengthMeasure| ≤ C*(n:ℝ)*s^((((∑ i ∈ U,d i):ℕ):ℤ)-1) *
            patternScale H₀ kSlots seams u₀ v₀ w₀ U.card g s := by
  intro T U H₀ kSlots seams
  let V := DisjointSourceWindow.pairCurveWindow R S j k
  have hV : 0 ≤ V := pair_curve_window_nonneg R S j k hR
  let box := physicalBox (Fintype.card p.Edge) V
  let μ := positiveLengthMeasure.restrict box
  have hbox : MeasurableSet box := measurableSet_physicalBox _ V
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict_physicalBox _ V
  obtain ⟨C,M,hC,hM,hBound⟩ := actual_signed_ordered_profile_source_envelope W0 S0 F hF p hConn
    h d st0 st1 V hV R S hR hS j k hj hk f q e hCaps
  have hMass : 0 ≤ μ.real univ := by positivity
  refine ⟨C*(μ.real univ+1),max M 5,by positivity,lt_max_of_lt_right (by norm_num),?_⟩
  intro g n hg hn hSize s
  have h5 := (le_max_right M (5:ℝ)).trans (hSize.trans (min_le_left _ _))
  have hg3 : 3 ≤ g := by exact_mod_cast (show (3:ℝ) ≤ g by linarith only [h5])
  have hn1 : (1:ℝ) ≤ ((n-1:ℕ):ℝ) := by
    have h := (le_max_right M (5:ℝ)).trans (hSize.trans (min_le_right _ _))
    linarith
  have hn2 : 2 ≤ n := by
    have h : 1 ≤ n-1 := by exact_mod_cast hn1
    omega
  have hs : WP.Stable g n := by unfold WP.Stable; omega
  have h11 : (g,n) ≠ (1,1) := fun eq => by have := congrArg Prod.fst eq; dsimp only at this; omega
  have h20 : (g,n) ≠ (2,0) := fun eq => by have := congrArg Prod.fst eq; dsimp only at this; omega
  have hSaddle := (literal_parent_saddle_spec g n (by omega) hn2).1
  let keep (a : Fin (Fintype.card (Vertex p)+1) → ℕ) :=
    outsideGenus U a ∈ actualProfileAllocations T U e
      (g-genusDeficit (Fintype.card p.Edge) (Fintype.card (Vertex p)+1) U h)
  let K (x : PositiveLengths (Fintype.card p.Edge)) := ∑' a : ExteriorInner n p,
    if keep a.1 then printedSignedTerm F g n k1 k2 (h ∘ selectedRoots p) (d ∘ selectedRoots p)
      R S hR hS j k hj hk f q (.inl ⟨p,a⟩) x else 0
  let Rg := (n:ℝ)*s^((((∑ i ∈ U,d i):ℕ):ℤ)-1) *
    patternScale H₀ kSlots seams u₀ v₀ w₀ U.card g s
  change |∫ x,K x ∂positiveLengthMeasure| ≤ C*(μ.real univ+1) * (n:ℝ) *
    s^((((∑ i ∈ U,d i):ℕ):ℤ)-1) * patternScale H₀ kSlots seams u₀ v₀ w₀ U.card g s
  let J (x : PositiveLengths (Fintype.card p.Edge)) :=
    (∑' a : ExteriorInner n p, @ite ℝ (keep a.1) (Classical.propDecidable _)
      (printedSignedTerm F g n k1 k2 (h ∘ selectedRoots p) (d ∘ selectedRoots p)
        R S hR hS j k hj hk f q (.inl ⟨p,a⟩) x) 0) / 1
  have hKJ : K = J := by
    funext x
    unfold K J
    rw [div_one]
    apply tsum_congr
    intro a
    by_cases ha : keep a.1 <;> simp only [ha,ite_true,ite_false]
  have hReduce : (∫ x,K x ∂positiveLengthMeasure) = ∫ x,K x ∂μ := by
    rw [hKJ]
    exact printed_signed_exterior_integral_eq_physical_box W0 S0 F hF cutTopology
      g n k1 k2 hs h11 h20 p (h ∘ selectedRoots p) (d ∘ selectedRoots p)
      R S hR hS j k hj hk f q keep 1
  rw [hReduce,← Real.norm_eq_abs]
  have hNonneg : 0 ≤ Rg := by
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (zpow_nonneg hSaddle.1.le _))
      (patternScale_pos H₀ kSlots seams u₀ v₀ w₀ U.card g (by omega) s
        ⟨hSaddle.1.le,hSaddle.2⟩).le
  have hAbs : ∀ᵐ x ∂μ, ‖K x‖ ≤ C*Rg := by
    filter_upwards [ae_restrict_mem (μ := positiveLengthMeasure) hbox] with x hxbox
    have hb := (hBound g n hg hn ((le_max_left _ _).trans hSize) x
      (fun i => ⟨(x.property i).le,hxbox i⟩)).2
    simpa only [Real.norm_eq_abs,K,keep,Rg,s,mul_assoc] using hb
  calc
    _ ≤ (C*Rg)*μ.real univ := norm_integral_le_of_norm_le_const hAbs
    _ ≤ (C*Rg)*(μ.real univ+1) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hC.le hNonneg)
    _ = _ := by unfold Rg; ring

end WP.V5.Stage1.PairKernelFold
