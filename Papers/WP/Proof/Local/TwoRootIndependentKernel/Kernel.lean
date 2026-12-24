import Papers.WP.Proof.Local.TwoRootIndependentKernel.Indices

/-! A literal independent two-root source integrand. Its only ingredients
are actual WP child masses, actual source I_f, and the original finite cut
arrays; no expectation, error, bound or limit is a data field. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
universe u v
namespace WP.V5.Stage1.JointPositiveKernel
open WP.External WP.V5.Local WP.V5.Local.TupleIntegral WP.V5.GenuineChildCut
open WP.V5.RawFibre WP.V5.Local.CutSlot WP.V5.SourceSlotRealization WP.V5.CutEdgeReindex
open WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.PairSourceWeight
open WP.V5.Stage1.PositivePairSource WP.V5.Stage1.PairSigned
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P} (F : FibreFamily G)
  {n r k1 k2 : ℕ} (p : SlotPattern (k1+k2))
  (a : (Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)))
  (e : Fin r≃Fin (Fintype.card (SlotPattern.Edge p))) (x : PositiveLengths r)
  (R S : ℝ) (hR : 0≤R) (hS : 0≤S) (j k : ℕ) (hj : 0<j) (hk : 0<k)
  (f : BorelWindowTest R j) (q : BorelWindowTest S k)

/-- Both original root functionals on ONE common physical vector, and
EVERY unselected child WP mass once. Unstable formal allocations are zero. -/
def independentPositiveKernel : ℝ≥0∞:=
  let E:=(twoRootSkeleton p e).cutData a.1 a.2
  if st : ∀v,WP.Stable (E.genus v) (E.boundaryCount v) then
    (∏v∈(Finset.univ.erase (selectedRoots p 0)).erase (selectedRoots p 1),
      G.wpMeasure (E.genus v) (E.boundaryCount v) (E.boundaryLengths x.val v) univ)*
    ENNReal.ofReal (sourceWPIntegral F (E.genus (selectedRoots p 0))
      (cuspCount E (selectedRoots p 0)) k1
      (stable_cusp_first E (selectedRoots p 0) (independentFirstLab p e a.1 a.2) (st _))
      (firstSourceLengths p (positiveLengthEquiv e.symm x)).val
      (firstSourceLengths p (positiveLengthEquiv e.symm x)).property R hR j hj (positiveTest f))*
    ENNReal.ofReal (sourceWPIntegral F (E.genus (selectedRoots p 1))
      (cuspCount E (selectedRoots p 1)) k2
      (stable_cusp_first E (selectedRoots p 1) (independentSecondLab p e a.1 a.2) (st _))
      (secondSourceLengths p (positiveLengthEquiv e.symm x)).val
      (secondSourceLengths p (positiveLengthEquiv e.symm x)).property S hS k hk (positiveTest q))
  else 0

end WP.V5.Stage1.JointPositiveKernel
