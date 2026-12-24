import Papers.WP.Proof.Local.TwoRootKernelFold.SignedOrderedProfileBound

/-! The exact unrescaled endpoint envelope for the original signed profile. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w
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
/-- The original signed two-carrier profile retains the explicit stable
value and marking factors and the sharp Gamma-convolution power.
The bound holds at every subcritical parent saddle allowed by T.4. -/
theorem actual_signed_ordered_profile_source_envelope {k1 k2 u₀ v₀ w₀ : ℕ}
    (p : SlotPattern (k1+k2))
    (hConn : (twoRootSkeleton p (Equiv.refl _)).Connected)
    (h d : Fin (Fintype.card (Vertex p)+1) → ℕ)
    (st0 : WP.Stable (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1))
    (st1 : WP.Stable (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2))
    (L₀ : ℝ) (hL₀ : 0 ≤ L₀)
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
        ∀ x : PositiveLengths (Fintype.card p.Edge), (∀ i,x.val i ∈ Icc (0 : ℝ) L₀) →
          let s := primitiveSaddleX g n
          s ∈ Ioo (0 : ℝ) xCritical ∧
          |(∑' a : ExteriorInner n p,
            if outsideGenus U a.1 ∈ actualProfileAllocations T U e
              (g-genusDeficit (Fintype.card p.Edge) (Fintype.card (Vertex p)+1) U h) then
              printedSignedTerm F g n k1 k2 (h ∘ selectedRoots p) (d ∘ selectedRoots p)
                R S hR hS j k hj hk f q (.inl ⟨p,a⟩) x
            else 0)| ≤ C*(n:ℝ)*s^((((∑ i ∈ U,d i):ℕ):ℤ)-1) *
              patternScale H₀ kSlots seams u₀ v₀ w₀ U.card g s := by
  intro T U H₀ kSlots seams
  have hne : selectedRoots p 0 ≠ selectedRoots p 1 :=
    fun he => (by decide : (0 : Fin 2) ≠ 1) ((selectedRoots_injective p) he)
  have hU : U.card = 2 := Finset.card_pair hne
  have hRoot (i) (hi : i ∈ U) : WP.Stable (h i) (T.degree i + d i) := by
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · simpa only [T, first_degree, Nat.add_comm] using st0
    · simpa only [T, second_degree, Nat.add_comm] using st1
  have hCover (f) : T.edgeVertex (f,0) ∈ U ∨ T.edgeVertex (f,1) ∈ U := by
    obtain ⟨j,i,hi⟩ := independent_two_root_edge_cover p (Equiv.refl _) f
    have hm : selectedRoots p i ∈ U := by
      fin_cases i
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hEdge : T.edgeVertex (f,j) ∈ U := hi.symm ▸ hm
    fin_cases j
    · exact Or.inl hEdge
    · exact Or.inr hEdge
  obtain ⟨B,M,hB,hM,hBound⟩ :=
    actual_profile_kernel_fixed_profile P G T hConn U e hCaps (Or.inr hU) hCover h d hRoot L₀ hL₀
  obtain ⟨C,hC,hWeight⟩ :=
    original_signed_ordered_weight_box_bound W0 S0 F hF p h d st0 st1 L₀ hL₀ R S hR hS j k hj hk f q
  refine ⟨(C+1)*B,M,by positivity,hM,?_⟩
  intro g n hg hN hSize x hxbox
  obtain ⟨hs,hK₀,hK₁⟩ := hBound g n hg hN hSize x.val hxbox
  have hn : 1 ≤ n := by
    have hpositive := hM.trans_le (hSize.trans (min_le_right _ _))
    have hNat : 0 < n-1 := by exact_mod_cast hpositive
    omega
  have hParent : WP.Stable g n := by
    have hpositive := hM.trans_le (hSize.trans (min_le_left _ _))
    have hg' : 1 ≤ g := by
      by_contra hh
      have hg0 : g = 0 := by omega
      norm_num [hg0] at hpositive
    unfold WP.Stable
    omega
  let D := genusDeficit (Fintype.card p.Edge) (Fintype.card (Vertex p)+1) U h
  let allocation := actualProfileAllocations T U e (g-D)
  have hdensity := printed_signed_exterior_profile_density W0 S0 F hF p hConn h d g hn hParent
    st0 st1 x R S hR hS j k hj hk f q allocation (actualProfileAllocations_sum T U e _)
  let L0 := firstSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm x)
  let L1 := secondSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm x)
  let I0 := sourceWPIntegral F (h (selectedRoots p 0)) (d (selectedRoots p 0)) k1 st0
    L0.val L0.property R hR j hj f /
      wpVolume G (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1)
        (carrierBoundaryLengths (d (selectedRoots p 0)) L0.val)
  let I1 := sourceWPIntegral F (h (selectedRoots p 1)) (d (selectedRoots p 1)) k2 st1
    L1.val L1.property S hS k hk q /
      wpVolume G (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2)
        (carrierBoundaryLengths (d (selectedRoots p 1)) L1.val)
  let weight := ((∏ i,x.val i) / ((k1.factorial : ℝ)*(k2.factorial : ℝ))) * (I0*I1)
  let kernel := profileKernel P G T U h d g n allocation x.val / cuspVolume G g n
  change 0 ≤ kernel at hK₀
  have hW : |weight| ≤ C := hWeight x hxbox
  refine ⟨hs,?_⟩
  change |∑' a : ExteriorInner n p,
    if outsideGenus U a.1 ∈ allocation then
      printedSignedTerm F g n k1 k2 (h ∘ selectedRoots p) (d ∘ selectedRoots p)
        R S hR hS j k hj hk f q (.inl ⟨p,a⟩) x
    else 0| ≤ _
  calc
    _ = |weight*kernel| := by
      dsimp only at hdensity
      rw [hdensity]
      congr 1
      dsimp only [weight,kernel,I0,I1,L0,L1]
      ring
    _ ≤ (C+1)*kernel := by
      rw [abs_mul,abs_of_nonneg hK₀]
      exact mul_le_mul_of_nonneg_right (hW.trans (by linarith)) hK₀
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hK₁ (by linarith : 0 ≤ C+1)
      simpa only [mul_assoc] using h

end WP.V5.Stage1.PairKernelFold
