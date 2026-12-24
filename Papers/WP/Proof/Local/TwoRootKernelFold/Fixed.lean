import Papers.WP.Proof.Local.TwoRootKernelFold.Allocations

/-! The actual independent joint kernel is the product of its two actual
root ratios and the full ORIGINAL cut volume product. This is a finite
identity, not a product-limit or covariance assumption. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace WP.V5.Stage1.PairKernelFold
open WP.External WP.V5.Local WP.V5.Local.TupleIntegral WP.V5.RawFibre WP.V5.Spectral
open WP.V5.Local.CutSlot WP.V5.SourceSlotRealization WP.V5.CutEdgeReindex WP.V5.GenuineChildCut
open WP.V5.BoundaryRelabelProposal.Actual WP.V5.Stage1.CutBoundary
open WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.PositivePairSource WP.V5.Stage1.PairSourceWeight
open WP.V5.Stage1.JointPositiveKernel WP.V5.Stage1.PairSigned WP.V5.SignedWP
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P} (F : FibreFamily G)

/-- At fixed TWO inherited genus/cusp types, both actual root ratios
are independent of every exterior allocation. The same positive physical
vector and actual F remain, with all source stability proofs explicit. -/
theorem independent_kernel_fixed_root_types {n r k1 k2 : ℕ} (p : SlotPattern (k1+k2))
    (a : (Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)))
    (e : Fin r≃Fin (Fintype.card (SlotPattern.Edge p))) (x : PositiveLengths r)
    (st : ∀v,WP.Stable (((twoRootSkeleton p e).cutData a.1 a.2).genus v)
      (((twoRootSkeleton p e).cutData a.1 a.2).boundaryCount v))
    (h0 d0 h1 d1 : ℕ) (st0 : WP.Stable h0 (d0+k1)) (st1 : WP.Stable h1 (d1+k2))
    (hg0 : a.1 (selectedRoots p 0)=h0)
    (hd0 : cuspCount ((twoRootSkeleton p e).cutData a.1 a.2) (selectedRoots p 0)=d0)
    (hg1 : a.1 (selectedRoots p 1)=h1)
    (hd1 : cuspCount ((twoRootSkeleton p e).cutData a.1 a.2) (selectedRoots p 1)=d1)
    (R S : ℝ) (hR : 0≤R) (hS : 0≤S) (j k : ℕ) (hj : 0<j) (hk : 0<k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k) :
    independentPositiveKernel F p a e x R S hR hS j k hj hk f q=
      ENNReal.ofReal (sourceWPIntegral F h0 d0 k1 st0
        (firstSourceLengths p (positiveLengthEquiv e.symm x)).val
        (firstSourceLengths p (positiveLengthEquiv e.symm x)).property R hR j hj (positiveTest f) /
        wpVolume G h0 (d0+k1) (carrierBoundaryLengths d0
          (firstSourceLengths p (positiveLengthEquiv e.symm x)).val))*
      ENNReal.ofReal (sourceWPIntegral F h1 d1 k2 st1
        (secondSourceLengths p (positiveLengthEquiv e.symm x)).val
        (secondSourceLengths p (positiveLengthEquiv e.symm x)).property S hS k hk (positiveTest q) /
        wpVolume G h1 (d1+k2) (carrierBoundaryLengths d1
          (secondSourceLengths p (positiveLengthEquiv e.symm x)).val))*
      ENNReal.ofReal (((twoRootSkeleton p e).cutData a.1 a.2).volumeProduct G x.val):=by
  let E:=(twoRootSkeleton p e).cutData a.1 a.2
  let L0:=firstSourceLengths p (positiveLengthEquiv e.symm x)
  let L1:=secondSourceLengths p (positiveLengthEquiv e.symm x)
  have hi0:=source_integral_congr_indices F (E.genus (selectedRoots p 0))
    (cuspCount E (selectedRoots p 0)) h0 d0 k1 hg0 hd0
    (stable_cusp_first E (selectedRoots p 0) (independentFirstLab p e a.1 a.2) (st _))
    st0 L0 L0 rfl R hR j hj (positiveTest f)
  have hi1:=source_integral_congr_indices F (E.genus (selectedRoots p 1))
    (cuspCount E (selectedRoots p 1)) h1 d1 k2 hg1 hd1
    (stable_cusp_first E (selectedRoots p 1) (independentSecondLab p e a.1 a.2) (st _))
    st1 L1 L1 rfl S hS k hk (positiveTest q)
  have hv0 : wpVolume G (E.genus (selectedRoots p 0)) (cuspCount E (selectedRoots p 0)+k1)
      (carrierBoundaryLengths (cuspCount E (selectedRoots p 0)) L0.val)=
      wpVolume G h0 (d0+k1) (carrierBoundaryLengths d0 L0.val):=by
    change wpVolume G (a.1 (selectedRoots p 0)) (cuspCount E (selectedRoots p 0)+k1) _=_
    rw [hg0,hd0]
  have hv1 : wpVolume G (E.genus (selectedRoots p 1)) (cuspCount E (selectedRoots p 1)+k2)
      (carrierBoundaryLengths (cuspCount E (selectedRoots p 1)) L1.val)=
      wpVolume G h1 (d1+k2) (carrierBoundaryLengths d1 L1.val):=by
    change wpVolume G (a.1 (selectedRoots p 1)) (cuspCount E (selectedRoots p 1)+k2) _=_
    rw [hg1,hd1]
  have hK:=independent_kernel_volume_ratios F p a e x R S hR hS j k hj hk f q
  dsimp only at hK
  rw [dite_eq_left st] at hK
  rw [hK]
  change ENNReal.ofReal (_ / _)*ENNReal.ofReal (_ / _)*ENNReal.ofReal (E.volumeProduct G x.val)=_
  rw [hi0,hi1,hv0,hv1]

end WP.V5.Stage1.PairKernelFold
