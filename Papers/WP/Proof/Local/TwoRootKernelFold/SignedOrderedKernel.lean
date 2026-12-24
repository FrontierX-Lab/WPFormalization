import Papers.WP.Proof.Local.TwoRootKernelFold.PrintedOrderedKernel
import Papers.WP.Proof.Local.TwoCarrierTypedSigned.Pointwise

/-! Exact signed ordered-carrier exterior density on the original length space. -/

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


/-- The common signed-series calculation for the full genus sum and
each of its profile restrictions. Absolute convergence comes from
the four positive parts. -/
theorem signed_ordered_series_factor {E : Type*} {R S : ℝ} {j k : ℕ}
    (f : BorelWindowTest R j) (q : BorelWindowTest S k)
    (N : BorelWindowTest R j → BorelWindowTest S k → E → ℝ≥0∞)
    (K : E → ℝ) (C : ℝ)
    (I0 : BorelWindowTest R j → ℝ) (I1 : BorelWindowTest S k → ℝ)
    (hFin : ∀ f' q', (∑' t, N f' q' t) ≠ ⊤)
    (hReal : ∀ f' q', (∑' t, N f' q' t).toReal = C * I0 (positiveTest f') * I1 (positiveTest q'))
    (hP0 : I0 f = I0 (positiveTest f) - I0 (negativeTest f))
    (hP1 : I1 q = I1 (positiveTest q) - I1 (negativeTest q))
    (hK : ∀ t, K t =
      (N f q t).toReal - (N f (negWindowTest q) t).toReal -
        (N (negWindowTest f) q t).toReal + (N (negWindowTest f) (negWindowTest q) t).toReal) :
    (∑' t, K t) = C * (I0 f * I1 q) := by
  let M (f' : BorelWindowTest R j) (q' : BorelWindowTest S k) := fun t => (N f' q' t).toReal
  have hM (f' : BorelWindowTest R j) (q' : BorelWindowTest S k) : Summable (M f' q') :=
    ENNReal.summable_toReal (hFin f' q')
  have hSum (f' : BorelWindowTest R j) (q' : BorelWindowTest S k) :
      (∑' t, M f' q' t) = C * I0 (positiveTest f') * I1 (positiveTest q') :=
    (ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top (hFin f' q'))).symm.trans (hReal f' q')
  let fp := negWindowTest f
  let qp := negWindowTest q
  calc
    _ = ∑' t, (M f q t - M f qp t - M fp q t + M fp qp t) := tsum_congr hK
    _ = (∑' t, M f q t) - (∑' t, M f qp t) - (∑' t, M fp q t) + (∑' t, M fp qp t) := by
      exact (((hM f q).sub (hM f qp)).sub (hM fp q)).tsum_add (hM fp qp) |>.trans (by
        rw [((hM f q).sub (hM f qp)).tsum_sub (hM fp q), (hM f q).tsum_sub (hM f qp)])
    _ = _ := by
      rw [hSum, hSum, hSum, hSum, hP0, hP1]
      simp only [fp, qp, positive_neg_window_eq]
      ring

include hF in
/-- On every actual edge vector, the existing signed printed exterior
series factors into the two original signed root ratios and the complete
original joint volume kernel. Both ordered slot factorials are retained. -/
theorem printed_signed_exterior_density {n k1 k2 : ℕ} (p : SlotPattern (k1+k2))
    (hConn : (twoRootSkeleton p (Equiv.refl _)).Connected)
    (h d : Fin (Fintype.card (Vertex p)+1) → ℕ) (g : ℕ)
    (hn : 1 ≤ n) (hParent : WP.Stable g n)
    (st0 : WP.Stable (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1))
    (st1 : WP.Stable (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2))
    (x : PositiveLengths (Fintype.card p.Edge))
    (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) (j k : ℕ) (hj : 0 < j) (hk : 0 < k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k) :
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
      printedSignedTerm F g n k1 k2 (h ∘ selectedRoots p) (d ∘ selectedRoots p)
        R S hR hS j k hj hk f q (.inl ⟨p,t⟩) x) =
      ((∏ e, x.val e) / ((k1.factorial : ℝ)*(k2.factorial : ℝ))) *
        ((jointKernel P G T U h d g n x.val / cuspVolume G g n) * (t0*t1)) := by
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
    printedNNTerm F g n k1 k2 (h ∘ selectedRoots p) (d ∘ selectedRoots p)
      R S hR hS j k hj hk f' q' (.inl ⟨p,t⟩) x
  let W : ℝ≥0∞ := (∏ e, ENNReal.ofReal (x.val e)) *
    (((k1.factorial : ℝ≥0∞)*(k2.factorial : ℝ≥0∞))⁻¹)
  let J := jointKernel P G T U h d g n x.val
  let C := W.toReal * (J / cuspVolume G g n)
  have hVol := WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G g n hParent hn
  have hJ : 0 ≤ J := by
    unfold J jointKernel rootCuspKernel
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
    unfold N
    rw [printed_ordered_exterior_eq_uncapped, uncapped_joint_kernel_at_fixed_types F p hConn h d g st0 st1]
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
      printedSignedTerm F g n k1 k2 (h ∘ selectedRoots p) (d ∘ selectedRoots p)
        R S hR hS j k hj hk f q (.inl ⟨p,t⟩) x) =
    ((∏ e, x.val e) / ((k1.factorial : ℝ)*(k2.factorial : ℝ))) *
      ((J / cuspVolume G g n) * (I0 f * I1 q))
  have hWReal : W.toReal = (∏ e, x.val e) / ((k1.factorial : ℝ)*(k2.factorial : ℝ)) := by
    have hx (i : Fin (Fintype.card p.Edge)) : (ENNReal.ofReal (x.val i)).toReal = x.val i :=
      ENNReal.toReal_ofReal (x.property i).le
    simp only [W, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_prod, hx, div_eq_mul_inv]
  calc
    _ = C * (I0 f * I1 q) := signed_ordered_series_factor f q N _ C I0 I1 hFin hReal hP0 hP1
      (fun t => printed_signed_term_parts W0 S0 F hF g n k1 k2
        (h ∘ selectedRoots p) (d ∘ selectedRoots p) R S hR hS j k hj hk f q (.inl ⟨p,t⟩) x)
    _ = _ := by simp only [C,hWReal]; ring

include hF in
/-- The complete signed original exterior series now has the printed
coefficient ratio on every common physical edge vector. -/
theorem printed_signed_exterior_coefficient_density {n k1 k2 : ℕ} (p : SlotPattern (k1+k2))
    (hConn : (twoRootSkeleton p (Equiv.refl _)).Connected)
    (h d : Fin (Fintype.card (Vertex p)+1) → ℕ) (g : ℕ)
    (hn : 1 ≤ n) (hParent : WP.Stable g n)
    (hN : d (selectedRoots p 0) + d (selectedRoots p 1) ≤ n)
    (st0 : WP.Stable (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1))
    (st1 : WP.Stable (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2))
    (x : PositiveLengths (Fintype.card p.Edge))
    (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) (j k : ℕ) (hj : 0 < j) (hk : 0 < k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k) :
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
      printedSignedTerm F g n k1 k2 (h ∘ selectedRoots p) (d ∘ selectedRoots p)
        R S hR hS j k hj hk f q (.inl ⟨p,t⟩) x) =
      ((∏ e, x.val e) / ((k1.factorial : ℝ)*(k2.factorial : ℝ))) *
        ((if genusDeficit (Fintype.card p.Edge) (Fintype.card (Vertex p)+1) U h ≤ g then
          ((n : ℝ)*(2*Real.pi^2)^((p.selfPairs : ℤ)-(k1 : ℤ)-(k2 : ℤ)) /
            ((d (selectedRoots p 0)).factorial * (d (selectedRoots p 1)).factorial)) *
          rootVolumeProduct P G T U h d x.val *
          (PowerSeries.coeff (n-(d (selectedRoots p 0)+d (selectedRoots p 1)))
            (boundaryGraphSeries P G (outsideDegrees T U) (outsideLengths T U x.val) g
              (genusDeficit (Fintype.card p.Edge) (Fintype.card (Vertex p)+1) U h)) /
              realCoeff (iteratedDeriv 1 (Phi P g)) (n-1))
        else 0) * (t0*t1)) := by
  have hRatio := original_ordered_pair_parent_coefficient_ratio (P := P) (G := G)
    p hConn h d g hn hParent hN st0 st1 x
  dsimp only
  rw [← hRatio]
  exact printed_signed_exterior_density W0 S0 F hF p hConn h d g hn hParent st0 st1 x
    R S hR hS j k hj hk f q

end WP.V5.Stage1.PairKernelFold
