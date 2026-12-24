import Papers.WP.Proof.Local.SourceWPOuterAssembly.Factors

/-! The actual signed WP root kernel through ALL classes and EVERY original
complete Euler genus/cusp allocation. No numeric-volume model replaces I_f. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.OuterAssembly
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.RawFibre WP.V5.RecoveredSigned WP.V5.CutEdgeReindex WP.V5.SlotMatching
open WP.V5.SourceSlotRealization WP.Critical WP.V5.Stage1.RootedClasses WP.V5.SourceLabels WP.V5.GlobalAllocation
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}{hc:CompleteAmbient A}
 {SB:SourceBundle A hc}(W0:ClassicalWPSource SB)(S:ClassicalBorderedSlices W0)
 (F:FibreFamily G)
 (hF:∀(a b:ℕ)(st:WP.Stable a b)(L:Fin b→ℝ)(hL:∀i,0≤L i)
   (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
   (rho:MarkedRepresentation (W0.typeData a b st).referencePeripheral L),
   F a b st L hL R hR j hj f
     ((S.typeSource a b st).toOriginal L hL (toModuli rho))=
     WP.V5.ActualSignedFibre.signedFibre
       (WP.V5.ActualCutFibres.representedCoreGroup
         (W0.typeData a b st).referencePeripheral L rho) R j (extendWindowTest f.val))
 (T:MulticurveTopology.{u,v,w,z} G H){n r:ℕ}(g M:ℕ)

open WP.V5.RootType WP.V5.RootCuspClass WP.V5.Local.CutSlot

open WP.V5.GenuineChildCut WP.V5.PatternKernel WP.V5.SignedCutIntegral WP.V5.NativeRootBudget WP.V5.RootType

/-- SAME original positive physical edge box; only its edge order is
explicit rather than carried inside the dependent CutCase index. -/
def orderedLengthMeasure (rr:ℕ)(W:ℝ) : Measure (PositiveLengths rr) :=
 (positiveLengthMeasure (r:=rr)).restrict (physicalBox rr W)

include hF in
/-- Finite actual cases at ONE physical edge count may be integrated
before the true full-class normalization, using genuine case integrability. -/
theorem fixed_order_integral_sum
 (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)(rr:Fin (rootCap R j+3))
 (hInt:∀o:T.Orbit g n rr.val,Integrable (typeExpandedCase F T g n R hR j hj f ⟨rr,o⟩)
   (orderedLengthMeasure rr.val (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)))) :
 (∑o:T.Orbit g n rr.val,∫x,typeExpandedCase F T g n R hR j hj f ⟨rr,o⟩ x
   ∂orderedLengthMeasure rr.val (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)))=
 (rr.val.factorial:ℝ)⁻¹*∫x,allocationPhysicalSum (n:=n) F g (rootCap R j) R hR j hj f x
   ∂orderedLengthMeasure rr.val (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)) := by
 calc
  _=(∫x,∑o:T.Orbit g n rr.val,typeExpandedCase F T g n R hR j hj f ⟨rr,o⟩ x
      ∂orderedLengthMeasure rr.val (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2))):=
    (integral_finsetSum Finset.univ (fun o _ho=>hInt o)).symm
  _=(∫x,(rr.val.factorial:ℝ)⁻¹*allocationPhysicalSum (n:=n) F g (rootCap R j) R hR j hj f x
      ∂orderedLengthMeasure rr.val (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2))):=by
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro x
    exact actual_case_sum_eq_source_allocations W0 S F hF T g R hR j hj f rr x
  _=_:=integral_const_mul _ _

/-- Actual complete allocation sum over ALL original ordered edge counts,
with the exact original inverse edge factorial still displayed. -/
def orderedSourceIntegral (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j) : ℝ :=
 ∑rr:Fin (rootCap R j+3),(rr.val.factorial:ℝ)⁻¹*
   ∫x,allocationPhysicalSum (n:=n) F g (rootCap R j) R hR j hj f x
     ∂orderedLengthMeasure rr.val (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2))

include hF in
/-- Original dependent cut-case sum equals the actual source allocation
integral. This finite Fubini uses EVERY true case's absolute integrability. -/
theorem original_cases_eq_ordered_source
 (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
 (hInt:∀q:CutCase T g n R j,Integrable (typeExpandedCase F T g n R hR j hj f q)
   (caseMeasure T g n R j q)) :
 (∑q:CutCase T g n R j,∫x,typeExpandedCase F T g n R hR j hj f q x ∂caseMeasure T g n R j q)=
 orderedSourceIntegral (n:=n) F g R hR j hj f := by
 change (∑q:Σrr:Fin (rootCap R j+3),T.Orbit g n rr.val,
   ∫x,typeExpandedCase F T g n R hR j hj f q x ∂caseMeasure T g n R j q)=_
 rw [Fintype.sum_sigma]
 unfold orderedSourceIntegral
 apply Finset.sum_congr rfl
 intro rr _hrr
 exact fixed_order_integral_sum W0 S F hF T g R hR j hj f rr (fun o=>hInt ⟨rr,o⟩)

end WP.V5.OuterAssembly
