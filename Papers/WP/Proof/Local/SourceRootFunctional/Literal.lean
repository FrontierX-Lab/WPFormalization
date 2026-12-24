import Papers.WP.Proof.Local.SourcePositiveOrthant.FullPatterns

/-! Literal W.7 density: original I_f and ONE physical Jacobian multiply
the complete signed-Euler exterior allocation sum, including 1/V_g,n,
INSIDE the original positive-length integral. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped Classical BigOperators UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.RootFunctional
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.TupleIntegral WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP
open WP.V5.RawFibre WP.V5.ExteriorSource WP.V5.SourceLabels WP.V5.GenuineChildCut WP.V5.SourceUnbox
open WP.V5.SourceSlotRealization WP.Critical WP.V5.Spectral
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}{k n:ℕ}(p:SlotPattern k)
 (F:FibreFamily G)(g h0 a:ℕ)(hr:WP.Stable h0 (a+k))

/-- Actual distinguished root WP fibre, independent of exterior allocation. -/
def rootIntegralAt (x:PositiveLengths (Fintype.card p.Edge))
 (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j):ℝ:=
 sourceWPIntegral F h0 a k hr (p.slotLengths (fun e=>x.val (edgeLab p e)))
   (fun i=>by rw [source_slot_length p (fun _=>0) (fun i:Fin 0=>Fin.elim0 i)];exact x.property _)
   R hR j hj f

/-- Source multinomial times the SAME outside full WP volume product. -/
def exteriorWeight (E:ExteriorAllocation p g n h0 a)
 (x:PositiveLengths (Fintype.card p.Edge)):ℝ:=
 (n.factorial:ℝ)/(a.factorial*(∏b:Block p,((E.val.2 b).factorial:ℝ)))*
   ∏b:Block p,wpVolume G (E.val.1 b) (E.val.2 b+b.val.card)
     (carrierBoundaryLengths (E.val.2 b)
       (fun i=>p.slotLengths (fun e=>x.val (edgeLab p e)) ((blockEnum p b i).val)))

/-- Exact printed allocation sum and parent V inside the source integral. -/
def literalExteriorKernel (x:PositiveLengths (Fintype.card p.Edge))
 (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j):ℝ:=
 let _ : Finite (ExteriorAllocation p g n h0 a):=finiteExteriorAllocation p g n h0 a hr
 let _ : Fintype (ExteriorAllocation p g n h0 a):=Fintype.ofFinite _
 rootIntegralAt p F h0 a hr x R hR j hj f*(∏e,x.val e)*
   ∑E:ExteriorAllocation p g n h0 a,exteriorWeight (G:=G) p g h0 a E x/cuspVolume G g n

/-- Pointwise factoring only; no positivity or analytic premise. -/
theorem literal_kernel_eq_sum (x:PositiveLengths (Fintype.card p.Edge))
 (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j):
 let _ : Finite (ExteriorAllocation p g n h0 a):=finiteExteriorAllocation p g n h0 a hr
 let _ : Fintype (ExteriorAllocation p g n h0 a):=Fintype.ofFinite _
 literalExteriorKernel (n:=n) p F g h0 a hr x R hR j hj f=
   (∑E:ExteriorAllocation p g n h0 a,
     exteriorPhysicalKernel p F g h0 a hr E x R hR j hj f)/cuspVolume G g n:=by
 dsimp only
 unfold literalExteriorKernel
 rw [Finset.mul_sum,Finset.sum_div]
 apply Finset.sum_congr rfl
 intro E _
 unfold exteriorWeight exteriorPhysicalKernel sourceAllocationKernel rootIntegralAt
 ring

def literalPatternIntegral (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j):ℝ:=
 ∫x,literalExteriorKernel (n:=n) p F g h0 a hr x R hR j hj f ∂positiveLengthMeasure

/-- True signed finite Fubini puts the entire allocation sum INSIDE the
original outer integral. Its integrability premise is an internal consumer;
the final source producer supplies the independently proved actual bounds. -/
theorem literal_pattern_integral_eq
 (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
 (hInt:∀E:ExteriorAllocation p g n h0 a,
   Integrable (fun x=>exteriorPhysicalKernel p F g h0 a hr E x R hR j hj f) positiveLengthMeasure):
 literalPatternIntegral (n:=n) p F g h0 a hr R hR j hj f=
   positiveExteriorPatternIntegral (n:=n) F g p h0 a hr R hR j hj f/cuspVolume G g n:=by
 let _ : Finite (ExteriorAllocation p g n h0 a):=finiteExteriorAllocation p g n h0 a hr
 let _ : Fintype (ExteriorAllocation p g n h0 a):=Fintype.ofFinite _
 unfold literalPatternIntegral positiveExteriorPatternIntegral
 rw [integral_congr_ae (Filter.Eventually.of_forall (fun x=>
   literal_kernel_eq_sum (n:=n) p F g h0 a hr x R hR j hj f)),integral_div,
   integral_finsetSum Finset.univ (fun E _=>hInt E)]

end WP.V5.RootFunctional
