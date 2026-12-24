import Papers.WP.Proof.Spectral.Huang.ActualJointAllocation.Source
import Papers.WP.Proof.Local.TwoRootKernelFold.Allocations

/-! Fixed inherited genus/cusp types factor out their TWO actual AH
averages. This is the same physical volume and same literal source vector,
not a change from orbital weights to tuple statistics. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal
namespace WP.V5.AHJointAllocation
open WP.External WP.Critical WP.External.HyperbolicPacking WP.V5.Spectral
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.CutSlot WP.V5.GenuineChildCut WP.V5.OrbitalVolume
open WP.V5.SourceSlotRealization WP.V5.Stage1.TwoRootSkeleton WP.V5.CutEdgeReindex
open WP.V5.Stage1.PositivePairSource WP.V5.Stage1.PairSourceWeight WP.V5.Stage1.PairKernelFold
open WP.V5.OrbitalSlotAverage WP.V5.AHJointKernel

/-- Definition-level positivity for the literal all-repetition actual
normalized AH integral at an arbitrary cusp-first source point. -/
theorem actual_average_nonnegative {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    (M:HuangBorderedModuliFamily.{u,v,w} G) (h a k:ℕ) (st:WP.Stable h (a+k))
    (x:Fin k→ℝ) (f:ℝ→ℝ) (T:ℝ) (hf:∀t,0≤f t):
    0≤huangCarrierFibre G M h a k st x f T:=by
  unfold huangCarrierFibre
  split_ifs
  · exact div_nonneg (integral_nonneg (fun Y=>WP.V5.CutOrbital.intrinsic_orbital_nonneg _ f T hf)) ENNReal.toReal_nonneg
  · exact le_rfl

variable {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
  {hc:CompleteAmbient A} {SB:SourceBundle A hc} (W0:ClassicalWPSource SB)
  (Slices:ClassicalBorderedSlices W0) (M:HuangBorderedModuliFamily.{u,v,w} G)
  (N:NativeBorderedFamilySource Slices M)

include W0 Slices N in
/-- At fixed inherited types the two actual normalized averages depend
on no exterior allocation. Nonnegativity permits the NN factorization;
the signed case is retained at the earlier real value dictionary. -/
theorem independent_orbital_fixed_types {n r k1 k2:ℕ}
    (p:SlotPattern (k1+k2))
    (a:(Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)))
    (e:Fin r≃Fin (Fintype.card (SlotPattern.Edge p))) (x:PositiveLengths r)
    (st:∀c,WP.Stable (((twoRootSkeleton p e).cutData a.1 a.2).genus c)
      (((twoRootSkeleton p e).cutData a.1 a.2).boundaryCount c))
    (h0 d0 h1 d1:ℕ) (st0:WP.Stable h0 (d0+k1)) (st1:WP.Stable h1 (d1+k2))
    (hk1:1≤k1) (hk2:1≤k2)
    (hg0:a.1 (selectedRoots p 0)=h0)
    (hd0:cuspCount ((twoRootSkeleton p e).cutData a.1 a.2) (selectedRoots p 0)=d0)
    (hg1:a.1 (selectedRoots p 1)=h1)
    (hd1:cuspCount ((twoRootSkeleton p e).cutData a.1 a.2) (selectedRoots p 1)=d1)
    (f q:ℝ→ℝ) (T S B C:ℝ) (hf:HuangTest f T B) (hq:HuangTest q S C)
    (hfn:∀t,0≤f t) (hqn:∀t,0≤q t):
    independentOrbitalKernel M p a e x f q T S=
      ENNReal.ofReal (huangCarrierFibre G M h0 d0 k1 st0
        (firstSourceLengths p (positiveLengthEquiv e.symm x)).val f T)*
      ENNReal.ofReal (huangCarrierFibre G M h1 d1 k2 st1
        (secondSourceLengths p (positiveLengthEquiv e.symm x)).val q S)*
      ENNReal.ofReal (((twoRootSkeleton p e).cutData a.1 a.2).volumeProduct G x.val):=by
  let E:=(twoRootSkeleton p e).cutData a.1 a.2
  have h0c:=WP.V5.OrbitalClass.fibre_type_congr M
    (a.1 (selectedRoots p 0)) h0 (cuspCount E (selectedRoots p 0)) d0 k1 hg0 hd0
    (independent_first_boundary_count p e a.1 a.2 ▸st _) st0
    (firstSourceLengths p (positiveLengthEquiv e.symm x)).val
    (firstSourceLengths p (positiveLengthEquiv e.symm x)).val rfl f T
  have h1c:=WP.V5.OrbitalClass.fibre_type_congr M
    (a.1 (selectedRoots p 1)) h1 (cuspCount E (selectedRoots p 1)) d1 k2 hg1 hd1
    (independent_second_boundary_count p e a.1 a.2 ▸st _) st1
    (secondSourceLengths p (positiveLengthEquiv e.symm x)).val
    (secondSourceLengths p (positiveLengthEquiv e.symm x)).val rfl q S
  have hv:0≤E.volumeProduct G x.val:=by
    unfold MulticurveCutData.volumeProduct
    exact Finset.prod_nonneg (fun _ _=>ENNReal.toReal_nonneg)
  have ha0:=actual_average_nonnegative M h0 d0 k1 st0
    (firstSourceLengths p (positiveLengthEquiv e.symm x)).val f T hfn
  have ha1:=actual_average_nonnegative M h1 d1 k2 st1
    (secondSourceLengths p (positiveLengthEquiv e.symm x)).val q S hqn
  rw [independent_pair_source_value W0 Slices M N p a e st hk1 hk2 x f q T S B C hf hq]
  change ENNReal.ofReal (E.volumeProduct G x.val*_ * _)=_
  rw [h0c,h1c,ENNReal.ofReal_mul (mul_nonneg hv ha0),ENNReal.ofReal_mul hv]
  ac_rfl

end WP.V5.AHJointAllocation
