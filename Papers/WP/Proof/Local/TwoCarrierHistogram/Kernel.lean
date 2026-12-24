import Papers.WP.Proof.Local.TwoCarrierHistogram.Coordinates
import Papers.WP.Proof.Local.TwoRootIndependentKernel.Kernel

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
universe u v
namespace WP.V5.Stage1.PairHistogram
open WP.External WP.Critical WP.V5.Local WP.V5.Local.TupleIntegral WP.V5.Local.CutSlot
open WP.V5.RawFibre WP.V5.GenuineChildCut WP.V5.SourceSlotRealization WP.V5.CutEdgeReindex
open WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.PositivePairSource WP.V5.Stage1.JointPositiveKernel
open WP.V5.Stage1.PairSourceWeight WP.V5.Stage1.PairSigned
open WP.V5.Stage1.SkeletonSeries WP.V5.Stage1.PooledPair WP.Task2.CoefficientsWindows
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}(F:FibreFamily G)
 {r k1 k2:ℕ}(p:SlotPattern (k1+k2))(e:Fin r≃Fin (Fintype.card p.Edge))
 (h:Fin (Fintype.card (Vertex p)+1)→ℕ)
 (a:Fin (Fintype.card (Vertex p)+1)→₀ℕ)(x:PositiveLengths r)
 (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
 (f:BorelWindowTest R j)(q:BorelWindowTest S k)

/-- Literal fixed-histogram two-root integrand: the TWO original source
integrals and every complement WP volume on the SAME physical vector.
There is no expected value, equality, asymptotic or count field. -/
def histogramPositiveKernel:ℝ≥0∞:=
  if st:∀v,WP.Stable (h v) ((twoRootSkeleton p e).degree v+a v) then
    (∏v∈(Finset.univ.erase (selectedRoots p 0)).erase (selectedRoots p 1),
      ENNReal.ofReal (wpVolume G (h v) ((twoRootSkeleton p e).degree v+a v)
        (extendBoundaryLengths ((twoRootSkeleton p e).degree v+a v)
          (physicalLengths (twoRootSkeleton p e) x.val v))))*
    ENNReal.ofReal (sourceWPIntegral F (h (selectedRoots p 0)) (a (selectedRoots p 0)) k1
      (first_stable p e h a st)
      (firstSourceLengths p (positiveLengthEquiv e.symm x)).val
      (firstSourceLengths p (positiveLengthEquiv e.symm x)).property R hR j hj (positiveTest f))*
    ENNReal.ofReal (sourceWPIntegral F (h (selectedRoots p 1)) (a (selectedRoots p 1)) k2
      (second_stable p e h a st)
      (secondSourceLengths p (positiveLengthEquiv e.symm x)).val
      (secondSourceLengths p (positiveLengthEquiv e.symm x)).property S hS k hk (positiveTest q))
  else 0

/-- Every original individually-labelled cusp assignment gives EXACTLY
this histogram kernel. Stable and unstable branches are both proved. -/
theorem independent_kernel_eq_histogram {n:ℕ}
    (cs:Fin n→Fin (Fintype.card (Vertex p)+1)):
    independentPositiveKernel F p (h,cs) e x R S hR hS j k hj hk f q=
      histogramPositiveKernel F p e h (cutCuspHistogram cs) x R S hR hS j k hj hk f q:=by
  let E:=(twoRootSkeleton p e).cutData h cs
  by_cases hst:∀v,WP.Stable (h v) ((twoRootSkeleton p e).degree v+cutCuspHistogram cs v)
  · have hs:∀v,WP.Stable (E.genus v) (E.boundaryCount v):=
      actual_histogram_stable p e h (cutCuspHistogram cs) hst cs rfl
    have hv (v:Fin E.components):
        G.wpMeasure (E.genus v) (E.boundaryCount v) (E.boundaryLengths x.val v) univ=
        ENNReal.ofReal (wpVolume G (h v) ((twoRootSkeleton p e).degree v+cutCuspHistogram cs v)
          (extendBoundaryLengths ((twoRootSkeleton p e).degree v+cutCuspHistogram cs v)
            (physicalLengths (twoRootSkeleton p e) x.val v))):=by
      calc
        _=ENNReal.ofReal (wpVolume G (E.genus v) (E.boundaryCount v) (E.boundaryLengths x.val v)):=
          (ENNReal.ofReal_toReal (G.finite_volume _ _ _ (hs v)
            (E.boundaryLengths_nonneg x.val (fun i=>(x.property i).le) v))).symm
        _=_:=congrArg ENNReal.ofReal
          (actual_component_volume (twoRootSkeleton p e) P G h cs x.val (fun i=>(x.property i).le) v (hs v))
    have hi0:=source_integral_congr_indices F (E.genus (selectedRoots p 0)) (cuspCount E (selectedRoots p 0))
      (h (selectedRoots p 0)) (cutCuspHistogram cs (selectedRoots p 0)) k1 rfl
      (cuspCount_histogram (twoRootSkeleton p e) h cs (selectedRoots p 0))
      (stable_cusp_first E (selectedRoots p 0) (independentFirstLab p e h cs) (hs _))
      (first_stable p e h (cutCuspHistogram cs) hst)
      (firstSourceLengths p (positiveLengthEquiv e.symm x))
      (firstSourceLengths p (positiveLengthEquiv e.symm x)) rfl R hR j hj (positiveTest f)
    have hi1:=source_integral_congr_indices F (E.genus (selectedRoots p 1)) (cuspCount E (selectedRoots p 1))
      (h (selectedRoots p 1)) (cutCuspHistogram cs (selectedRoots p 1)) k2 rfl
      (cuspCount_histogram (twoRootSkeleton p e) h cs (selectedRoots p 1))
      (stable_cusp_first E (selectedRoots p 1) (independentSecondLab p e h cs) (hs _))
      (second_stable p e h (cutCuspHistogram cs) hst)
      (secondSourceLengths p (positiveLengthEquiv e.symm x))
      (secondSourceLengths p (positiveLengthEquiv e.symm x)) rfl S hS k hk (positiveTest q)
    dsimp only [E] at hs hv hi0 hi1
    simp only [independentPositiveKernel,dite_eq_left hs,histogramPositiveKernel,dite_eq_left hst]
    exact congrArg₂ (fun a b:ℝ≥0∞=>a*b)
      (congrArg₂ (fun a b:ℝ≥0∞=>a*b)
        (Finset.prod_congr rfl (fun v _=>hv v)) (congrArg ENNReal.ofReal hi0)) (congrArg ENNReal.ofReal hi1)
  · have hs:¬(∀v,WP.Stable (E.genus v) (E.boundaryCount v)):=by
      intro hs
      apply hst
      intro v
      exact (stable_iff (twoRootSkeleton p e) h cs v).mp (hs v)
    dsimp only [E] at hs
    simp only [independentPositiveKernel,dite_eq_right hs,histogramPositiveKernel,dite_eq_right hst]

end WP.V5.Stage1.PairHistogram
