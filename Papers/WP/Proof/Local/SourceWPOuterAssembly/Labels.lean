import Papers.WP.Proof.Local.SourceWPOuterAssembly.Orders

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

open WP.V5.GlobalEdges

open WP.V5.ExteriorSource

/-- Stability of the original distinguished type is a consequence of the
actual complete allocation, not an extra source-result assumption. -/
theorem root_assignment_stable {kk:ℕ}(p:SlotPattern kk)(h0 a:ℕ)
 (z:RootCuspAssignments p g h0 a (n:=n)) : WP.Stable h0 (a+kk) := by
 have stq(v):WP.Stable (z.val.val.1 v)
     ((skeleton p).degree v+cutCuspHistogram z.val.val.2 v):=
   (WP.V5.Stage1.SkeletonSeries.stable_iff (skeleton p) z.val.val.1 z.val.val.2 v).mp
     ((Finset.mem_filter.mp z.val.property).2 v)
 have h:=label_root_stable p z.val.val.1 (cutCuspHistogram z.val.val.2) stq
 rw [complete_root_genus p g h0 z.val,z.property] at h
 exact h

/-- Literal source exterior-allocation integral, with original multinomial,
physical boundary vectors and ONE Jacobian, on the original edge box. -/
def exteriorPatternIntegral {kk:ℕ}(p:SlotPattern kk)(h0 a:ℕ)(hr:WP.Stable h0 (a+kk))
 (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j) : ℝ :=
 let _ : Finite (ExteriorAllocation p g n h0 a):=finiteExteriorAllocation p g n h0 a hr
 let _ : Fintype (ExteriorAllocation p g n h0 a):=Fintype.ofFinite _
 ∑E:ExteriorAllocation p g n h0 a,∫y,exteriorPhysicalKernel p F g h0 a hr E y R hR j hj f
   ∂orderedLengthMeasure (Fintype.card p.Edge) (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2))

include hF in
theorem actual_exterior_term_integrable_all_signatures
 (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)
 (f:BorelWindowTest R j){kk:ℕ}(p:SlotPattern kk)(h0 a:ℕ)(hr:WP.Stable h0 (a+kk))
 (hBudget:2*h0+a+kk≤rootCap R j+2)(E:ExteriorAllocation p g n h0 a) :
 Integrable (fun y=>exteriorPhysicalKernel p F g h0 a hr E y R hR j hj f)
   (orderedLengthMeasure (Fintype.card p.Edge) (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2))) := by
 exact source_exterior_integrable_of_nominal p W0 S F hF g h0 a hr _ R hR j hj f
   (rootCap R j) hBudget (fun z _ => actual_physical_kernel_integrable W0 S F hF
     ((skeleton p).cutData z.val.1 z.val.2) (root p) (Finset.mem_filter.mp z.property).2
     _ R (by positivity) hR j hj f) E

include hF T in
/-- Every literal exterior term's integrability is proved for the SAME F;
existing family_ext discharges the two producer witnesses internally. -/
theorem actual_exterior_term_integrable
 (hg:WP.Stable g n)(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(hLarge:rootCap R j+2<g)
 (f:BorelWindowTest R j){kk:ℕ}(p:SlotPattern kk)(h0 a:ℕ)(hr:WP.Stable h0 (a+kk))
 (hBudget:2*h0+a+kk≤rootCap R j+2)(E:ExteriorAllocation p g n h0 a) :
 Integrable (fun y=>exteriorPhysicalKernel p F g h0 a hr E y R hR j hj f)
   (orderedLengthMeasure (Fintype.card p.Edge) (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2))) := by
 exact actual_exterior_term_integrable_all_signatures W0 S F hF g R hR j hj f p h0 a hr hBudget E

include hF in
theorem canonical_labels_eq_exterior_pattern_all_signatures
 (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)
 (f:BorelWindowTest R j){kk:ℕ}(p:SlotPattern kk)(h0 a:ℕ)(hr:WP.Stable h0 (a+kk))
 (hBudget:2*h0+a+kk≤rootCap R j+2) :
 (∑z:RootCuspAssignments p g h0 a (n:=n),∫y,
   actualPhysicalKernel F ((skeleton p).cutData z.val.val.1 z.val.val.2)
     (root p) (Finset.mem_filter.mp z.val.property).2 y R hR j hj f
     ∂orderedLengthMeasure (Fintype.card p.Edge) (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)))=
 exteriorPatternIntegral (n:=n) F g p h0 a hr R hR j hj f := by
 let mu:=orderedLengthMeasure (Fintype.card p.Edge) (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2))
 let : Finite (ExteriorAllocation p g n h0 a):=finiteExteriorAllocation p g n h0 a hr
 let : Fintype (ExteriorAllocation p g n h0 a):=Fintype.ofFinite _
 let leftKer(z:RootCuspAssignments p g h0 a (n:=n))(y:PositiveLengths (Fintype.card p.Edge)):=
   actualPhysicalKernel F ((skeleton p).cutData z.val.val.1 z.val.val.2)
     (root p) (Finset.mem_filter.mp z.val.property).2 y R hR j hj f
 let rightKer(E:ExteriorAllocation p g n h0 a)(y:PositiveLengths (Fintype.card p.Edge)):=
   exteriorPhysicalKernel p F g h0 a hr E y R hR j hj f
 have hZ(z:RootCuspAssignments p g h0 a (n:=n)):Integrable (leftKer z) mu:=
   actual_physical_kernel_integrable W0 S F hF _ _ _ _ R (by positivity) hR j hj f
 have hE(E:ExteriorAllocation p g n h0 a):Integrable (rightKer E) mu:=
   actual_exterior_term_integrable_all_signatures W0 S F hF g R hR j hj f p h0 a hr hBudget E
 have hp(y:PositiveLengths (Fintype.card p.Edge)):
     (∑z:RootCuspAssignments p g h0 a (n:=n),leftKer z y)=
       ∑E:ExteriorAllocation p g n h0 a,rightKer E y:=by
   have h:=actual_complete_assignment_sum_source_exterior (n:=n) p W0 S F hF g h0 a hr y.val y.property R hR j hj f
   dsimp only at h
   have h':=congrArg (fun v:ℝ=>v*∏i,y.val i) h
   simpa only [leftKer,rightKer,assignmentKernel,actualPhysicalKernel,exteriorPhysicalKernel,Finset.sum_mul] using h'
 change (∑z:RootCuspAssignments p g h0 a (n:=n),∫y,leftKer z y ∂mu)=
   ∑E:ExteriorAllocation p g n h0 a,∫y,rightKer E y ∂mu
 calc
  _=(∫y,∑z:RootCuspAssignments p g h0 a (n:=n),leftKer z y ∂mu):=
    (integral_finsetSum Finset.univ (fun z _hz=>hZ z)).symm
  _=(∫y,∑E:ExteriorAllocation p g n h0 a,rightKer E y ∂mu):=
    integral_congr_ae (Filter.Eventually.of_forall hp)
  _=_:=integral_finsetSum Finset.univ (fun E _hE=>hE E)

include hF T in
/-- All original cusp labels and exterior genera regroup under the actual
signed integral, after independent absolute integrability of BOTH sides. -/
theorem canonical_labels_eq_exterior_pattern
 (hg:WP.Stable g n)(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(hLarge:rootCap R j+2<g)
 (f:BorelWindowTest R j){kk:ℕ}(p:SlotPattern kk)(h0 a:ℕ)(hr:WP.Stable h0 (a+kk))
 (hBudget:2*h0+a+kk≤rootCap R j+2) :
 (∑z:RootCuspAssignments p g h0 a (n:=n),∫y,
   actualPhysicalKernel F ((skeleton p).cutData z.val.val.1 z.val.val.2)
     (root p) (Finset.mem_filter.mp z.val.property).2 y R hR j hj f
     ∂orderedLengthMeasure (Fintype.card p.Edge) (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)))=
 exteriorPatternIntegral (n:=n) F g p h0 a hr R hR j hj f := by
 exact canonical_labels_eq_exterior_pattern_all_signatures W0 S F hF g R hR j hj f p h0 a hr hBudget

/-- The original boxed W.7 right side: exact 1/k!, original exterior
constraints, n!/(a! product a_i!), actual I_f, all child WP volumes and J_p. -/
def boxedExteriorFormula
 (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j) : ℝ :=
 ∑k:Fin (rootCap R j+3),(k.val.factorial:ℝ)⁻¹*
   ∑h0:Fin (rootCap R j+3),∑a:Fin (rootCap R j+3),
     if 2*h0.val+a.val+k.val≤rootCap R j+2 then
       ∑p:SlotPattern k.val,if hr:WP.Stable h0.val (a.val+k.val) then
         exteriorPatternIntegral (n:=n) F g p h0.val a.val hr R hR j hj f else 0 else 0

include hF in
theorem canonical_source_eq_exterior_all_signatures
 (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)
 (f:BorelWindowTest R j) :
 canonicalSourceIntegral (n:=n) F g R hR j hj f=boxedExteriorFormula (n:=n) F g R hR j hj f := by
 unfold canonicalSourceIntegral boxedExteriorFormula
 apply Finset.sum_congr rfl
 intro k _hk
 congr 1
 apply Finset.sum_congr rfl
 intro h0 _hh0
 apply Finset.sum_congr rfl
 intro a _ha
 by_cases hb:2*h0.val+a.val+k.val≤rootCap R j+2
 · simp only [ite_eq_left hb]
   apply Finset.sum_congr rfl
   intro p _hp
   by_cases hr:WP.Stable h0.val (a.val+k.val)
   · rw [dite_eq_left hr]
     exact canonical_labels_eq_exterior_pattern_all_signatures W0 S F hF g R hR j hj f p h0.val a.val hr hb
   · rw [dite_eq_right hr]
     apply Finset.sum_eq_zero
     intro z _hz
     exact False.elim (hr (root_assignment_stable (g:=g) p h0.val a.val z))
 · simp only [ite_eq_right hb]

include hF T in
/-- Genuine full cusp/genus reindexing of the actual source expectation's
canonical integral; unstable root fibres are proved empty BEFORE integration. -/
theorem canonical_source_eq_exterior
 (hg:WP.Stable g n)(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(hLarge:rootCap R j+2<g)
 (f:BorelWindowTest R j) :
 canonicalSourceIntegral (n:=n) F g R hR j hj f=boxedExteriorFormula (n:=n) F g R hR j hj f := by
 exact canonical_source_eq_exterior_all_signatures W0 S F hF g R hR j hj f

end WP.V5.OuterAssembly
