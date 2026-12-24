import Papers.WP.Proof.Local.TwoRootKernelFold.SignedOrderedEndpoint
import Papers.WP.Proof.Local.TwoRootKernelFold.SignedOrderedProfile
import Papers.WP.Proof.Combinatorics.DenseTwoCarrierEndpoint.Profile

/-! The quantified cusp endpoint estimate for a true signed exterior profile. -/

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
/-- The original fixed-planar/stable signed two-carrier profile has the
paper endpoint powers, on its true common physical length box. -/
theorem actual_signed_ordered_profile_endpoint_bound {k1 k2 u₀ v₀ w₀ : ℕ}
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
        ∀ x : PositiveLengths (Fintype.card p.Edge), (∀ f,x.val f ∈ Icc (0 : ℝ) L₀) →
          |(∑' a : ExteriorInner n p,
            if outsideGenus U a.1 ∈ actualProfileAllocations T U e (g-D) then
              printedSignedTerm F g n k1 k2 (h ∘ selectedRoots p) (d ∘ selectedRoots p)
                R S hR hS j k hj hk f q (.inl ⟨p,a⟩) x
            else 0) / (n:ℝ)^2| ≤
            C*(g:ℝ)^(3-2*(H₀:ℤ)-(kSlots:ℤ)+(u₀:ℤ)-(w₀:ℤ)) *
              Real.rpow (1-primitiveSaddleX g n/xCritical)
                ((5*(H₀:ℝ)+3*((kSlots:ℝ)-(u₀:ℝ)-2)- (seams:ℝ) - (v₀:ℝ))/2) := by
  intro T U D H₀ kSlots seams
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
  obtain ⟨B,M,x₀,hB,hM,h₀,h₀c,hBound⟩ :=
    actual_two_carrier_profile_endpoint P G T hConn U e hCaps hU hw hCover h d hRoot L₀ hL₀
  obtain ⟨C,hC,hWeight⟩ :=
    original_signed_ordered_weight_box_bound W0 S0 F hF p h d st0 st1 L₀ hL₀ R S hR hS j k hj hk f q
  refine ⟨(C+1)*B,M,x₀,by positivity,hM,h₀,h₀c,?_⟩
  intro g n hg hN hSize hx x hxbox
  have hbound := hBound g n hg hN hSize hx x.val hxbox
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
  let A := actualProfileAllocations T U e (g-D)
  have hdensity := printed_signed_exterior_profile_density W0 S0 F hF p hConn h d g hn hParent
    st0 st1 x R S hR hS j k hj hk f q A (actualProfileAllocations_sum T U e _)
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
  let weight := ((∏ f,x.val f) / ((k1.factorial : ℝ)*(k2.factorial : ℝ))) * (I0*I1)
  let K := (profileKernel P G T U h d g n A x.val/cuspVolume G g n)/(n:ℝ)^2
  have hW : |weight| ≤ C := hWeight x hxbox
  have hReassoc :
      (∑' a : ExteriorInner n p,
        if outsideGenus U a.1 ∈ A then
          printedSignedTerm F g n k1 k2 (h ∘ selectedRoots p) (d ∘ selectedRoots p)
            R S hR hS j k hj hk f q (.inl ⟨p,a⟩) x
        else 0) / (n:ℝ)^2 = weight*K := by
    dsimp only at hdensity
    rw [hdensity]
    dsimp [weight,K,I0,I1,L0,L1,U,T]
    ring
  change |(∑' a : ExteriorInner n p,
    if outsideGenus U a.1 ∈ A then
      printedSignedTerm F g n k1 k2 (h ∘ selectedRoots p) (d ∘ selectedRoots p)
        R S hR hS j k hj hk f q (.inl ⟨p,a⟩) x else 0) / (n:ℝ)^2| ≤ _
  have hK : 0 ≤ K := hbound.1
  rw [hReassoc,abs_mul,abs_of_nonneg hK]
  calc
    _ ≤ (C+1)*K := mul_le_mul_of_nonneg_right (hW.trans (by linarith)) hK
    _ ≤ (C+1)*(B*(g:ℝ)^(3-2*(H₀:ℤ)-(kSlots:ℤ)+(u₀:ℤ)-(w₀:ℤ)) *
          Real.rpow (1-primitiveSaddleX g n/xCritical)
            ((5*(H₀:ℝ)+3*((kSlots:ℝ)-(u₀:ℝ)-2)- (seams:ℝ) - (v₀:ℝ))/2)) :=
      mul_le_mul_of_nonneg_left hbound.2 (by positivity : 0 ≤ C+1)
    _ = _ := by ring

end WP.V5.Stage1.PairKernelFold
