import Papers.WP.Proof.Local.OriginalExteriorCoefficientReindex.Bound

/-! ONE actual source family, original W.7, complete ORIGINAL allocation
coefficient density and a uniform test-norm bound. No desired mean,
coefficient error, bound, or integrability result is an input field. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped Classical BigOperators UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.ExteriorSeries
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.RawFibre WP.V5.GenuineChildCut WP.V5.RootFunctional WP.V5.NativeRootBudget
open WP.V5.Stage1.BoundaryGraph WP.Task2.CoefficientsWindows WP.V5.SourceSlotRealization
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}{hc:CompleteAmbient A}
 {SB:SourceBundle A hc}(W0:ClassicalWPSource SB)(S:ClassicalBorderedSlices W0)

theorem positive_slots {k:ℕ}(p:SlotPattern k):0<k:=by
 by_contra hn
 have hk:k=0:=by omega
 subst k
 obtain ⟨b,hb⟩:=p.hasExterior
 obtain ⟨i,_hi⟩:=p.block_nonempty b hb
 exact Fin.elim0 i

/-- Common actual producer. The literal W.7 range stays g-large; the exact
coefficient identity applies to all stable parents with n>=1 (and returns
zero for n<a). The norm constant precedes ALL types/allocations/tests and
is independent of the parent g,n. The original n=0 law remains present. -/
theorem exists_actual_source_coefficient_and_norm:
 ∃F:FibreFamily G,
   (∀(a b:ℕ)(st:Stable a b)(L:Fin b→ℝ)(hL:∀i,0≤L i)
     (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
     (rho:MarkedRepresentation (W0.typeData a b st).referencePeripheral L),
     F a b st L hL R hR j hj f
       ((S.typeSource a b st).toOriginal L hL (toModuli rho))=
       WP.V5.ActualSignedFibre.signedFibre
         (WP.V5.ActualCutFibres.representedCoreGroup
           (W0.typeData a b st).referencePeripheral L rho) R j (extendWindowTest f.val)) ∧
   (∀(_T:MulticurveTopology.{u,v,w,z} G H)(g n:ℕ)(hg:Stable g n)
     (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j),rootCap R j+2<g→∀f:BorelWindowTest R j,
     (∫X,WP.V5.OuterSigned.sourceSigned (A.model g n X) (hc g n X)
       (SB.regularity g n hg X) R j (extendWindowTest f.val) ∂wpProbability G g n)=
       literalFullFormula F g n R hR j hj f) ∧
   (∀(g n h0 a k:ℕ)(p:SlotPattern k)(hr:Stable h0 (a+k)),Stable g n→1≤n→
     ∀(y:PositiveLengths (Fintype.card p.Edge))(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j),
     literalExteriorKernel (n:=n) p F g h0 a hr y R hR j hj f=
       if a≤n then (∏e,y.val e)*
         (((n:ℝ)*(2*Real.pi^2)^((p.selfPairs:ℤ)-(k:ℤ))/(a.factorial:ℝ))*
           normalizedFunctional h0 a k (rootIntegralAt p F h0 a hr y R hR j hj f)*
           (PowerSeries.coeff (n-a)
             (allocatedBoundarySeries P G (degree p) (physicalLengths p y) (genusFamily p g h0))/
             realCoeff (iteratedDeriv 1 (Phi P g)) (n-1))) else 0) ∧
   ∀(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j),∃C0:ℝ,0≤C0 ∧
     ∀(k:ℕ)(p:SlotPattern k)(h0 a:ℕ)(hr:Stable h0 (a+k)),
       2*h0+a+k≤rootCap R j+2→∀y:PositiveLengths (Fintype.card p.Edge),
       (∀e,y.val e≤4*R*(2*(j:ℝ)+(2*(j:ℝ))^2))→
       ∀(f:BorelWindowTest R j)(C:ℝ),0≤C→(∀t,|f.val t|≤C)→
       |normalizedFunctional h0 a k (rootIntegralAt p F h0 a hr y R hR j hj f)|≤C0*C:=by
 obtain ⟨F,hRep,hMean⟩:=exists_original_probability_literal_W7 W0 S
 refine ⟨F,hRep,?_,?_,?_⟩
 · intro T g n hg R hR j hj hLarge f
   exact (hMean T g n hg R hR j hj hLarge f).1
 · intro g n h0 a k p hr hg hn y R hR j hj f
   by_cases ha:a≤n
   · rw [ite_eq_left ha]
     exact literal_kernel_coefficient p F g h0 a hg hr hn ha y R hR j hj f
   · rw [ite_eq_right ha]
     exact literal_kernel_zero_of_cusps_lt p F g h0 a hr (lt_of_not_ge ha) y R hR j hj f
 · intro R hR j hj
   obtain ⟨C0,hC0,hBound⟩:=bounded_root_integral_uniform_norm W0 S F hRep R hR j hj
   refine ⟨C0,hC0,?_⟩
   intro k p h0 a hr hBudget y hy f C hC hfC
   let x:Fin k→ℝ:=p.slotLengths (fun e=>y.val (edgeLab p e))
   have hx:∀i,0<x i:=by
     intro i
     dsimp [x]
     rw [source_slot_length p (fun _=>0) (fun i:Fin 0=>Fin.elim0 i)]
     exact y.property _
   have hxW:∀i,x i≤4*R*(2*(j:ℝ)+(2*(j:ℝ))^2):=by
     intro i
     dsimp [x]
     rw [source_slot_length p (fun _=>0) (fun i:Fin 0=>Fin.elim0 i)]
     exact hy _
   exact hBound h0 a k hr (positive_slots p) hBudget x hx hxW f C hC hfC

end WP.V5.ExteriorSeries
