import Papers.WP.Proof.Local.SourcePositiveOrthant.Exterior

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
namespace WP.V5.SourceUnbox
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

open WP.V5.GenuineChildCut WP.V5.CutSupport WP.V5.SignedCutIntegral WP.V5.ActualSlots
open WP.V5.NativeRootBudget WP.V5.OuterAssembly WP.V5.ExteriorSource
variable (T:MulticurveTopology.{u,v,w,z} G H){n:ℕ}(g:ℕ)
/-- The literal source exterior integral over the WHOLE positive
orthant, with all source allocations and one physical Jacobian. -/
def positiveExteriorPatternIntegral {k:ℕ}(p:SlotPattern k)(h0 a:ℕ)(hr:WP.Stable h0 (a+k))
 (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j):ℝ:=
 let _ : Finite (ExteriorAllocation p g n h0 a):=finiteExteriorAllocation p g n h0 a hr
 let _ : Fintype (ExteriorAllocation p g n h0 a):=Fintype.ofFinite _
 ∑E:ExteriorAllocation p g n h0 a,∫y,exteriorPhysicalKernel p F g h0 a hr E y R hR j hj f
   ∂positiveLengthMeasure

def positiveExteriorFormula (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j):ℝ:=
 ∑k:Fin (rootCap R j+3),(k.val.factorial:ℝ)⁻¹*
   ∑h0:Fin (rootCap R j+3),∑a:Fin (rootCap R j+3),
     if 2*h0.val+a.val+k.val≤rootCap R j+2 then
       ∑p:SlotPattern k.val,if hr:WP.Stable h0.val (a.val+k.val) then
         positiveExteriorPatternIntegral (n:=n) F g p h0.val a.val hr R hR j hj f else 0
     else 0

include hF T in
/-- Full positive-orthant and boxed source formulas agree term by term,
using genuine individual signed integrability rather than cancellation. -/
theorem positive_exterior_formula_eq_boxed
 (hg:WP.Stable g n)(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(hLarge:rootCap R j+2<g)
 (f:BorelWindowTest R j):
 positiveExteriorFormula (n:=n) F g R hR j hj f=boxedExteriorFormula (n:=n) F g R hR j hj f:=by
 unfold positiveExteriorFormula boxedExteriorFormula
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
   · rw [dite_eq_left hr,dite_eq_left hr]
     unfold positiveExteriorPatternIntegral exteriorPatternIntegral
     apply Finset.sum_congr rfl
     intro E _hE
     exact (actual_exterior_integral_unboxed p W0 S F hF T g h0.val a.val hr
       hg R hR j hj hLarge f hb E).2
   · simp only [dite_eq_right hr]
 · simp only [ite_eq_right hb]

end WP.V5.SourceUnbox
