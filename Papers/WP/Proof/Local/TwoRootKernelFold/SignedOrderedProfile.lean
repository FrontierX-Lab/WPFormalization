import Papers.WP.Proof.Local.TwoRootKernelFold.SignedOrderedKernel
import Papers.WP.Proof.Local.TwoRootKernelFold.PrintedOrderedProfile
import Papers.WP.Proof.Combinatorics.RootedProfile.Classified

/-! The original signed ordered-carrier kernel at a fixed exterior profile. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w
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
/-- Each original signed fixed-type exterior profile factors into the two
actual signed root averages and the genuine finite profile volume sum. -/
theorem printed_signed_exterior_profile_density {n k1 k2 : ℕ} (p : SlotPattern (k1+k2))
    (hConn : (twoRootSkeleton p (Equiv.refl _)).Connected)
    (h d : Fin (Fintype.card (Vertex p)+1) → ℕ) (g : ℕ)
    (hn : 1 ≤ n) (hParent : WP.Stable g n)
    (st0 : WP.Stable (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1))
    (st1 : WP.Stable (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2))
    (x : PositiveLengths (Fintype.card p.Edge))
    (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) (j k : ℕ) (hj : 0 < j) (hk : 0 < k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k)
    (A : Finset (Fin (Finset.univ \
      ({selectedRoots p 0,selectedRoots p 1} : Finset (Fin (Fintype.card (Vertex p)+1)))).card → ℕ))
    (hA : ∀ a ∈ A, (∑ j,a j) = g -
      genusDeficit (Fintype.card p.Edge) (Fintype.card (Vertex p)+1)
        {selectedRoots p 0,selectedRoots p 1} h) :
    let T := twoRootSkeleton p (Equiv.refl _)
    let U : Finset _ := {selectedRoots p 0, selectedRoots p 1}
    let L0 := firstSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm x)
    let L1 := secondSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm x)
    let t0 := sourceWPIntegral F (h (selectedRoots p 0)) (d (selectedRoots p 0)) k1 st0
      L0.val L0.property R hR j hj f /
      wpVolume G (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1)
        (carrierBoundaryLengths (d (selectedRoots p 0)) L0.val)
    let t1 := sourceWPIntegral F (h (selectedRoots p 1)) (d (selectedRoots p 1)) k2 st1
      L1.val L1.property S hS k hk q /
      wpVolume G (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2)
        (carrierBoundaryLengths (d (selectedRoots p 1)) L1.val)
    (∑' t : ExteriorInner n p,
      if outsideGenus U t.1 ∈ A then
        printedSignedTerm F g n k1 k2 (h ∘ selectedRoots p) (d ∘ selectedRoots p)
          R S hR hS j k hj hk f q (.inl ⟨p,t⟩) x
      else 0) =
      ((∏ e, x.val e) / ((k1.factorial : ℝ)*(k2.factorial : ℝ))) *
        ((profileKernel P G T U h d g n A x.val / cuspVolume G g n) * (t0*t1)) := by
  let T := twoRootSkeleton p (Equiv.refl _)
  let U : Finset _ := {selectedRoots p 0, selectedRoots p 1}
  let L0 := firstSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm x)
  let L1 := secondSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm x)
  let V0 := wpVolume G (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1)
    (carrierBoundaryLengths (d (selectedRoots p 0)) L0.val)
  let V1 := wpVolume G (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2)
    (carrierBoundaryLengths (d (selectedRoots p 1)) L1.val)
  let I0 (f' : BorelWindowTest R j) :=
    sourceWPIntegral F (h (selectedRoots p 0)) (d (selectedRoots p 0)) k1 st0
      L0.val L0.property R hR j hj f' / V0
  let I1 (q' : BorelWindowTest S k) :=
    sourceWPIntegral F (h (selectedRoots p 1)) (d (selectedRoots p 1)) k2 st1
      L1.val L1.property S hS k hk q' / V1
  let N (f' : BorelWindowTest R j) (q' : BorelWindowTest S k) (t : ExteriorInner n p) :=
    if outsideGenus U t.1 ∈ A then
      printedNNTerm F g n k1 k2 (h ∘ selectedRoots p) (d ∘ selectedRoots p)
        R S hR hS j k hj hk f' q' (.inl ⟨p,t⟩) x
    else 0
  let W : ℝ≥0∞ := (∏ e, ENNReal.ofReal (x.val e)) *
    (((k1.factorial : ℝ≥0∞)*(k2.factorial : ℝ≥0∞))⁻¹)
  let J := profileKernel P G T U h d g n A x.val
  let C := W.toReal * (J / cuspVolume G g n)
  have hVol := WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G g n hParent hn
  have hJ : 0 ≤ J := by
    unfold J profileKernel rootCuspKernel
    apply Finset.sum_nonneg
    intro _ _
    apply Finset.sum_nonneg
    intro _ _
    split
    · unfold MulticurveCutData.volumeProduct
      exact Finset.prod_nonneg (fun _ _ => ENNReal.toReal_nonneg)
    · exact le_rfl
  have hFactor (f' : BorelWindowTest R j) (q' : BorelWindowTest S k) :
      (∑' t, N f' q' t) = W * (ENNReal.ofReal (cuspVolume G g n))⁻¹ *
        ((ENNReal.ofReal (I0 (positiveTest f')) * ENNReal.ofReal (I1 (positiveTest q'))) *
          ENNReal.ofReal J) := by
    exact printed_ordered_exterior_profile_density F p hConn h d g st0 st1
      x R S hR hS j k hj hk f' q' A hA
  have hW : W ≠ ⊤ := by
    apply ENNReal.mul_ne_top
    · exact ENNReal.prod_ne_top (fun _ _ => ENNReal.ofReal_ne_top)
    · apply ENNReal.inv_ne_top.mpr
      apply mul_ne_zero
      · exact_mod_cast (Nat.factorial_pos k1).ne'
      · exact_mod_cast (Nat.factorial_pos k2).ne'
  have hFin (f' : BorelWindowTest R j) (q' : BorelWindowTest S k) :
      (∑' t, N f' q' t) ≠ ⊤ := by
    rw [hFactor]
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top hW (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hVol).ne'))
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        ENNReal.ofReal_ne_top)
  have hNonneg0 (s : BorelWindowTest R j) : 0 ≤ I0 (positiveTest s) := by
    apply div_nonneg _ ENNReal.toReal_nonneg
    exact actual_sourceWPIntegral_positive_nonneg W0 S0 F hF _ _ _ st0
      L0.val L0.property R hR j hj s
  have hNonneg1 (s : BorelWindowTest S k) : 0 ≤ I1 (positiveTest s) := by
    apply div_nonneg _ ENNReal.toReal_nonneg
    exact actual_sourceWPIntegral_positive_nonneg W0 S0 F hF _ _ _ st1
      L1.val L1.property S hS k hk s
  have hReal (f' : BorelWindowTest R j) (q' : BorelWindowTest S k) :
      (∑' t, N f' q' t).toReal = C * I0 (positiveTest f') * I1 (positiveTest q') := by
    rw [hFactor]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hVol.le,
      ENNReal.toReal_ofReal hJ, ENNReal.toReal_ofReal (hNonneg0 f'),
      ENNReal.toReal_ofReal (hNonneg1 q')]
    unfold C
    ring
  have hP0 : I0 f = I0 (positiveTest f) - I0 (negativeTest f) := by
    simp only [I0]
    rw [source_integral_parts W0 S0 F hF _ _ _ st0 L0 R hR j hj f, sub_div]
  have hP1 : I1 q = I1 (positiveTest q) - I1 (negativeTest q) := by
    simp only [I1]
    rw [source_integral_parts W0 S0 F hF _ _ _ st1 L1 S hS k hk q, sub_div]
  change (∑' t : ExteriorInner n p,
      if outsideGenus U t.1 ∈ A then
        printedSignedTerm F g n k1 k2 (h ∘ selectedRoots p) (d ∘ selectedRoots p)
          R S hR hS j k hj hk f q (.inl ⟨p,t⟩) x
      else 0) =
    ((∏ e, x.val e) / ((k1.factorial : ℝ)*(k2.factorial : ℝ))) *
      ((J / cuspVolume G g n) * (I0 f * I1 q))
  have hWReal : W.toReal = (∏ e, x.val e) / ((k1.factorial : ℝ)*(k2.factorial : ℝ)) := by
    have hx (i : Fin (Fintype.card p.Edge)) : (ENNReal.ofReal (x.val i)).toReal = x.val i :=
      ENNReal.toReal_ofReal (x.property i).le
    simp only [W, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_prod, hx, div_eq_mul_inv]
  calc
    _ = C * (I0 f * I1 q) := signed_ordered_series_factor f q N _ C I0 I1 hFin hReal hP0 hP1
      (fun t => by
        by_cases ht : outsideGenus U t.1 ∈ A
        · simp only [N, ite_eq_left ht]
          exact printed_signed_term_parts W0 S0 F hF g n k1 k2
            (h ∘ selectedRoots p) (d ∘ selectedRoots p) R S hR hS j k hj hk f q (.inl ⟨p,t⟩) x
        · simp only [N, ite_eq_right ht, ENNReal.toReal_zero, sub_zero, zero_add])
    _ = _ := by simp only [C,hWReal]; ring

include hF in
/-- The literal classified numerator for each planar/stable exterior
profile in the actual printed signed two-carrier kernel. -/
theorem printed_signed_exterior_classified_coefficient {n k1 k2 b wv : ℕ} (p : SlotPattern (k1+k2))
    (hConn : (twoRootSkeleton p (Equiv.refl _)).Connected)
    (h d : Fin (Fintype.card (Vertex p)+1) → ℕ) (g : ℕ)
    (hn : 1 ≤ n) (hParent : WP.Stable g n)
    (hN : d (selectedRoots p 0) + d (selectedRoots p 1) ≤ n)
    (st0 : WP.Stable (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1))
    (st1 : WP.Stable (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2))
    (x : PositiveLengths (Fintype.card p.Edge))
    (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) (j k : ℕ) (hj : 0 < j) (hk : 0 < k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k)
    (e : Fin (Finset.univ \
      ({selectedRoots p 0, selectedRoots p 1} : Finset (Fin (Fintype.card (Vertex p)+1)))).card ≃
        Fin (b+wv)) :
    let T := twoRootSkeleton p (Equiv.refl _)
    let U : Finset _ := {selectedRoots p 0, selectedRoots p 1}
    let L0 := firstSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm x)
    let L1 := secondSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm x)
    let t0 := sourceWPIntegral F (h (selectedRoots p 0)) (d (selectedRoots p 0)) k1 st0
      L0.val L0.property R hR j hj f /
      wpVolume G (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1)
        (carrierBoundaryLengths (d (selectedRoots p 0)) L0.val)
    let t1 := sourceWPIntegral F (h (selectedRoots p 1)) (d (selectedRoots p 1)) k2 st1
      L1.val L1.property S hS k hk q /
      wpVolume G (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2)
        (carrierBoundaryLengths (d (selectedRoots p 1)) L1.val)
    let D := genusDeficit (Fintype.card p.Edge) (Fintype.card (Vertex p)+1) U h
    let A := actualProfileAllocations T U e (g-D)
    (∑' t : ExteriorInner n p,
      if outsideGenus U t.1 ∈ A then
        printedSignedTerm F g n k1 k2 (h ∘ selectedRoots p) (d ∘ selectedRoots p)
          R S hR hS j k hj hk f q (.inl ⟨p,t⟩) x
      else 0) =
    ((∏ f, x.val f) / ((k1.factorial : ℝ)*(k2.factorial : ℝ))) *
      ((if D ≤ g then
        ((n : ℝ)*(2*Real.pi^2)^((p.selfPairs : ℤ)-(k1 : ℤ)-(k2 : ℤ)) /
          ((d (selectedRoots p 0)).factorial * (d (selectedRoots p 1)).factorial)) *
        rootVolumeProduct P G T U h d x.val *
        (PowerSeries.coeff (n-(d (selectedRoots p 0)+d (selectedRoots p 1)))
          (classifiedGraphSeries P G b wv (g-D)
            (capDegreesOf T U e) (stableDegreesOf T U e)
            (capLengthsOf T U e x.val) (stableLengthsOf T U e x.val)) /
          WP.realCoeff (iteratedDeriv 1 (WP.Phi P g)) (n-1))
       else 0) * (t0*t1)) := by
  let T := twoRootSkeleton p (Equiv.refl _)
  let U : Finset _ := {selectedRoots p 0, selectedRoots p 1}
  let D := genusDeficit (Fintype.card p.Edge) (Fintype.card (Vertex p)+1) U h
  have hne : selectedRoots p 0 ≠ selectedRoots p 1 :=
    fun he => (by decide : (0 : Fin 2) ≠ 1) ((selectedRoots_injective p) he)
  have hs : ∀ i ∈ U, WP.Stable (h i) (T.degree i+d i) := by
    intro i hi
    simp only [U,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl
    · simpa only [T,WP.V5.Stage1.PairHistogram.first_degree,Nat.add_comm] using st0
    · simpa only [T,WP.V5.Stage1.PairHistogram.second_degree,Nat.add_comm] using st1
  have hsum : (∑ i ∈ U,d i) = d (selectedRoots p 0)+d (selectedRoots p 1) :=
    Finset.sum_pair hne
  have hfac : (∏ i ∈ U,((d i).factorial : ℝ)) =
      ((d (selectedRoots p 0)).factorial : ℝ)*((d (selectedRoots p 1)).factorial : ℝ) :=
    Finset.prod_pair hne
  have hpows : -(Fintype.card p.Edge : ℤ) = (p.selfPairs : ℤ)-(k1 : ℤ)-(k2 : ℤ) := by
    have hCount := WP.V5.ExteriorSource.source_edge_balance p
    omega
  have hRatio := actual_classified_profile_parent_ratio T U e P G hConn h d g n hn hParent
    hs (by rwa [hsum]) x.val (fun i => (x.property i).le)
  rw [hsum,hfac,hpows] at hRatio
  dsimp only
  rw [← hRatio]
  exact printed_signed_exterior_profile_density W0 S0 F hF p hConn h d g hn hParent st0 st1
    x R S hR hS j k hj hk f q (actualProfileAllocations T U e (g-D))
    (actualProfileAllocations_sum T U e _)

end WP.V5.Stage1.PairKernelFold
