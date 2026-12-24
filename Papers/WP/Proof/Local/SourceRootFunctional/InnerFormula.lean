import Papers.WP.Proof.Local.SourceRootFunctional.Literal

/-! Exact finite source formula with the complete allocation density and
parent volume INSIDE each positive-length integral. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
open Set MeasureTheory
open scoped Classical BigOperators UpperHalfPlane MatrixGroups ENNReal
universe u v
namespace WP.V5.RootFunctional
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.TupleIntegral WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP
open WP.V5.RawFibre WP.V5.ExteriorSource WP.V5.SourceLabels WP.V5.GenuineChildCut WP.V5.SourceUnbox
open WP.V5.NativeRootBudget
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}

def literalFullFormula (F:FibreFamily G)(g n:ℕ)
 (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j):ℝ:=
 ∑k:Fin (rootCap R j+3),(k.val.factorial:ℝ)⁻¹*
   ∑h0:Fin (rootCap R j+3),∑a:Fin (rootCap R j+3),
     if 2*h0.val+a.val+k.val≤rootCap R j+2 then
       ∑p:FullSlotPattern k.val,if hb:p.blocks.Nonempty then
         if hr:WP.Stable h0.val (a.val+k.val) then
           literalPatternIntegral (n:=n) (p.exterior hb) F g h0.val a.val hr R hR j hj f
         else 0
       else 0
     else 0

/-- This internal consumer is discharged by the actual source producer;
no integrability result remains an assumption of the public W.7 theorem. -/
theorem literal_full_formula_eq (F:FibreFamily G)(g n:ℕ)
 (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
 (hInt:∀(k:ℕ)(p:SlotPattern k)(h0 a:ℕ)(hr:Stable h0 (a+k)),
   2*h0+a+k≤rootCap R j+2→∀E:ExteriorAllocation p g n h0 a,
     Integrable (fun y=>exteriorPhysicalKernel p F g h0 a hr E y R hR j hj f) positiveLengthMeasure):
 literalFullFormula F g n R hR j hj f=
   fullPositiveExteriorFormula F g n R hR j hj f/cuspVolume G g n:=by
 unfold literalFullFormula fullPositiveExteriorFormula
 rw [Finset.sum_div]
 apply Finset.sum_congr rfl
 intro k _
 rw [mul_div_assoc]
 congr 1
 rw [Finset.sum_div]
 apply Finset.sum_congr rfl
 intro h0 _
 rw [Finset.sum_div]
 apply Finset.sum_congr rfl
 intro a _
 by_cases hBudget:2*h0.val+a.val+k.val≤rootCap R j+2
 · simp only [ite_eq_left hBudget]
   rw [Finset.sum_div]
   apply Finset.sum_congr rfl
   intro p _
   by_cases hb:p.blocks.Nonempty
   · rw [dite_eq_left hb,dite_eq_left hb]
     by_cases hr:Stable h0.val (a.val+k.val)
     · rw [dite_eq_left hr,dite_eq_left hr]
       exact literal_pattern_integral_eq (p.exterior hb) F g h0.val a.val hr R hR j hj f
         (hInt k.val (p.exterior hb) h0.val a.val hr hBudget)
     · simp only [dite_eq_right hr,zero_div]
   · simp only [dite_eq_right hb,zero_div]
 · simp only [ite_eq_right hBudget,zero_div]

end WP.V5.RootFunctional
