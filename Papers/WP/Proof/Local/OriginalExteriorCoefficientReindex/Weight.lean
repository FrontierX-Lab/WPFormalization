import Papers.WP.Proof.Local.OriginalExteriorCoefficientReindex.Volume
import Papers.WP.Proof.Local.SourceRootFunctional.Actual

/-! Original p-block physical vectors and weights are identified with the
same-G finite coefficient arrays. The root remains its actual signed I_f. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
universe u v
open scoped Classical BigOperators UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.ExteriorSeries
open WP.External WP.V5.Local WP.V5.Local.TupleIntegral WP.V5.ExteriorSource WP.V5.SourceSlotRealization
open WP.V5.GenuineChildCut WP.V5.RawFibre WP.V5.RootFunctional WP.V5.Spectral
open WP.Task2.CoefficientsWindows
variable {k n:ℕ}(p:SlotPattern k)

def physicalLengths (y:PositiveLengths (Fintype.card p.Edge)) (i:BlockIndex p):Fin (degree p i)→ℝ:=
 fun j=>p.slotLengths (fun e=>y.val (edgeLab p e)) ((blockEnum p (blockIndex p i) j).val)

theorem physicalLengths_pos (y:PositiveLengths (Fintype.card p.Edge))(i:BlockIndex p)(j:Fin (degree p i)):
 0<physicalLengths p y i j:=by
 unfold physicalLengths
 rw [source_slot_length p (fun _=>0) (fun i:Fin 0=>Fin.elim0 i)]
 exact y.property _

variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 (F:FibreFamily G)(g h0 a:ℕ)(hr:Stable h0 (a+k))

/-- The EXACT original multinomial/outside volume weight is the numeric
term of its actual finite allocation; no boundary-label or volume field
is supplied and no root volume is inserted. -/
theorem source_term_eq_functional (E:ExteriorAllocation p g n h0 a)
 (y:PositiveLengths (Fintype.card p.Edge))(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j):
 rootIntegralAt p F h0 a hr y R hR j hj f*exteriorWeight (G:=G) p g h0 a E y/cuspVolume G g n=
 labelledFunctionalTerm P G g n a (toNumeric p g n h0 a E).val.1 (degree p)
   (toNumeric p g n h0 a E).val.2 (physicalLengths p y)
   (rootIntegralAt p F h0 a hr y R hR j hj f):=by
 have hfac:(∏b:Block p,((E.val.2 b).factorial:ℝ))=
     ∏i:BlockIndex p,((E.val.2 (blockIndex p i)).factorial:ℝ):=
   ((blockIndex p).prod_comp (fun b=>((E.val.2 b).factorial:ℝ))).symm
 have hvol:(∏b:Block p,wpVolume G (E.val.1 b) (E.val.2 b+b.val.card)
     (carrierBoundaryLengths (E.val.2 b)
       (fun i=>p.slotLengths (fun e=>y.val (edgeLab p e)) ((blockEnum p b i).val))))=
     ∏i:BlockIndex p,wpVolume G (E.val.1 (blockIndex p i)) (degree p i+E.val.2 (blockIndex p i))
       (extendBoundaryLengths (degree p i+E.val.2 (blockIndex p i)) (physicalLengths p y i)):=by
   calc
    _=∏i:BlockIndex p,wpVolume G (E.val.1 (blockIndex p i))
       (E.val.2 (blockIndex p i)+(blockIndex p i).val.card)
       (carrierBoundaryLengths (E.val.2 (blockIndex p i)) (physicalLengths p y i)):=
       ((blockIndex p).prod_comp (fun b=>wpVolume G (E.val.1 b) (E.val.2 b+b.val.card)
         (carrierBoundaryLengths (E.val.2 b)
           (fun i=>p.slotLengths (fun e=>y.val (edgeLab p e)) ((blockEnum p b i).val))))).symm
    _= _ :=by
      apply Finset.prod_congr rfl
      intro i _
      have hs:Stable (E.val.1 (blockIndex p i)) (E.val.2 (blockIndex p i)+(blockIndex p i).val.card):=by
        have h:=E.property.2.2 (blockIndex p i)
        unfold Stable
        omega
      exact cuspFirst_volume P G _ _ _ (physicalLengths p y i) (fun j=>(physicalLengths_pos p y i j).le) hs
 unfold exteriorWeight labelledFunctionalTerm
 rw [hfac,hvol]
 change _=(rootIntegralAt p F h0 a hr y R hR j hj f)*(n.factorial:ℝ)*
   (∏i:BlockIndex p,wpVolume G (E.val.1 (blockIndex p i)) (degree p i+E.val.2 (blockIndex p i))
     (extendBoundaryLengths (degree p i+E.val.2 (blockIndex p i)) (physicalLengths p y i)))/
   ((a.factorial:ℝ)*(∏i:BlockIndex p,((E.val.2 (blockIndex p i)).factorial:ℝ))*cuspVolume G g n)
 ring

end WP.V5.ExteriorSeries
