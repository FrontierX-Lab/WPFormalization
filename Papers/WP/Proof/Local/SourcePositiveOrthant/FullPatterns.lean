import Papers.WP.Proof.Local.SourcePositiveOrthant.Source

/-! Exact source P_k includes a possibly empty exterior partition. Its
all-self-paired branch has NO original allocation in the source's uniform
large-genus range. The branch is removed by Euler, not by a new definition
asserting that those actual integrals vanish. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped Classical BigOperators UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.SourceUnbox
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.RawFibre WP.V5.GenuineChildCut WP.V5.NativeRootBudget WP.V5.ExteriorSource

/-- Literal partial matching and partition of remaining source slots.
Only individual blocks must be nonempty; the partition itself may be empty. -/
structure FullSlotPattern (k:ℕ) where
 pairs:Finset (Finset (Fin k))
 blocks:Finset (Finset (Fin k))
 pair_card:∀p∈pairs,p.card=2
 block_nonempty:∀b∈blocks,b.Nonempty
 pairs_disjoint:(pairs:Set (Finset (Fin k))).Pairwise Disjoint
 blocks_disjoint:(blocks:Set (Finset (Fin k))).Pairwise Disjoint
 pair_block_disjoint:∀p∈pairs,∀b∈blocks,Disjoint p b
 covers:pairs.biUnion id∪blocks.biUnion id=Finset.univ

namespace FullSlotPattern
variable {k:ℕ}
theorem ext (p q:FullSlotPattern k)(hp:p.pairs=q.pairs)(hb:p.blocks=q.blocks):p=q:=by
 cases p;cases q;cases hp;cases hb;rfl
instance fullPatternFintype:Fintype (FullSlotPattern k):=
 Fintype.ofInjective (fun p:FullSlotPattern k=>(p.pairs,p.blocks)) (by
   intro p q he;exact ext p q (congrArg Prod.fst he) (congrArg Prod.snd he))

def exterior (p:FullSlotPattern k)(hb:p.blocks.Nonempty):SlotPattern k where
 pairs:=p.pairs
 blocks:=p.blocks
 pair_card:=p.pair_card
 hasExterior:=hb
 block_nonempty:=p.block_nonempty
 pairs_disjoint:=p.pairs_disjoint
 blocks_disjoint:=p.blocks_disjoint
 pair_block_disjoint:=p.pair_block_disjoint
 covers:=p.covers

def ofExterior (p:SlotPattern k):FullSlotPattern k where
 pairs:=p.pairs
 blocks:=p.blocks
 pair_card:=p.pair_card
 block_nonempty:=p.block_nonempty
 pairs_disjoint:=p.pairs_disjoint
 blocks_disjoint:=p.blocks_disjoint
 pair_block_disjoint:=p.pair_block_disjoint
 covers:=p.covers

def exteriorEquiv:{p:FullSlotPattern k//p.blocks.Nonempty}≃SlotPattern k where
 toFun p:=p.val.exterior p.property
 invFun p:=⟨ofExterior p,p.hasExterior⟩
 left_inv p:=by apply Subtype.ext;exact ext _ _ rfl rfl
 right_inv p:=by exact WP.V5.SlotQuotient.pattern_ext _ _ rfl rfl

/-- The complete original cusp, SIGNED genus and stable-block conditions,
including when there are no exterior blocks at all. -/
def Admissible (p:FullSlotPattern k)(g n h0 a:ℕ)
 (gen cusps:{b//b∈p.blocks}→ℕ):Prop:=
 (∑b,cusps b)+a=n ∧
 (∑b,(gen b:ℤ))=(g:ℤ)-h0-k+p.pairs.card+p.blocks.card ∧
 ∀b,1≤2*(gen b:ℤ)+cusps b+b.val.card-2

/-- No source allocation exists on the omitted branch, uniformly before
ALL n, lengths and partial pairings. The actual root budget and the
original signed Euler constraint force the contradiction. -/
theorem no_empty_allocation (p:FullSlotPattern k)(he:p.blocks=∅)
 (M g n h0 a:ℕ)(hBudget:2*h0+a+k≤M+2)(hLarge:M+2<g)
 (gen cusps:{b//b∈p.blocks}→ℕ)(hAlloc:p.Admissible g n h0 a gen cusps):False:=by
 have hi:IsEmpty {b//b∈p.blocks}:=⟨fun b=>by simpa only [he,Finset.notMem_empty] using b.property⟩
 let _ :=hi
 have h:=hAlloc.2.1
 have hz:(∑b:{b//b∈p.blocks},(gen b:ℤ))=0:=by simp
 rw [hz,he,Finset.card_empty] at h
 omega

/-- Finite sum over ALL source patterns equals the nonempty-exterior sum.
The empty branch is zero because its allocation domain is empty in the
preceding theorem's exact source range. No symmetry factor is changed. -/
theorem sum_complete_eq_exterior (w:SlotPattern k→ℝ):
 (∑p:FullSlotPattern k,if hb:p.blocks.Nonempty then w (p.exterior hb) else 0)=
   ∑p:SlotPattern k,w p:=by
 let f:FullSlotPattern k→ℝ:=fun p=>if hb:p.blocks.Nonempty then w (p.exterior hb) else 0
 have hs:=Fintype.sum_subtype_add_sum_subtype (fun p:FullSlotPattern k=>p.blocks.Nonempty) f
 have hz:(∑p:{p:FullSlotPattern k//¬p.blocks.Nonempty},f p.val)=0:=by
   apply Finset.sum_eq_zero
   intro p _
   simp only [f,dite_eq_right p.property]
 rw [hz,add_zero] at hs
 calc
  _=∑p:{p:FullSlotPattern k//p.blocks.Nonempty},f p.val:=hs.symm
  _=∑p:{p:FullSlotPattern k//p.blocks.Nonempty},w (exteriorEquiv p):=by
   apply Finset.sum_congr rfl
   intro p _
   exact dite_eq_left p.property
  _=∑p:SlotPattern k,w p:=(exteriorEquiv (k:=k)).sum_comp w
end FullSlotPattern

universe u v w z
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}{hc:CompleteAmbient A}
 {SB:SourceBundle A hc}(W0:ClassicalWPSource SB)(S:ClassicalBorderedSlices W0)

/-- Complete source pattern range; an empty exterior partition contributes
its empty original allocation sum (proved empty in the source range). -/
def fullPositiveExteriorFormula (F:FibreFamily G)(g n:ℕ)
 (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j):ℝ:=
 ∑k:Fin (rootCap R j+3),(k.val.factorial:ℝ)⁻¹*
   ∑h0:Fin (rootCap R j+3),∑a:Fin (rootCap R j+3),
     if 2*h0.val+a.val+k.val≤rootCap R j+2 then
       ∑p:FullSlotPattern k.val,if hb:p.blocks.Nonempty then
         if hr:WP.Stable h0.val (a.val+k.val) then
           positiveExteriorPatternIntegral (n:=n) F g (p.exterior hb) h0.val a.val hr R hR j hj f
         else 0
       else 0
     else 0

theorem full_positive_formula_eq (F:FibreFamily G)(g n:ℕ)
 (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j):
 fullPositiveExteriorFormula F g n R hR j hj f=positiveExteriorFormula (n:=n) F g R hR j hj f:=by
 unfold fullPositiveExteriorFormula positiveExteriorFormula
 apply Finset.sum_congr rfl
 intro k _
 congr 1
 apply Finset.sum_congr rfl
 intro h0 _
 apply Finset.sum_congr rfl
 intro a _
 by_cases hb:2*h0.val+a.val+k.val≤rootCap R j+2
 · simp only [ite_eq_left hb]
   exact FullSlotPattern.sum_complete_eq_exterior (fun p:SlotPattern k.val=>
     if hr:WP.Stable h0.val (a.val+k.val) then
       positiveExteriorPatternIntegral (n:=n) F g p h0.val a.val hr R hR j hj f else 0)
 · simp only [ite_eq_right hb]

/-- Source-facing actual W.7 formula with the FULL source pattern range,
all physical positive lengths, exact 1/k!, complete genus/cusp allocations
and actual probability normalization. The empty allocation branch is
separately certified by no_empty_allocation under the SAME uniform budget. -/
theorem exists_original_probability_full_positive_formula:
 ∃F:FibreFamily G,
   (∀(a b:ℕ)(st:WP.Stable a b)(L:Fin b→ℝ)(hL:∀i,0≤L i)
     (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
     (rho:MarkedRepresentation (W0.typeData a b st).referencePeripheral L),
     F a b st L hL R hR j hj f
       ((S.typeSource a b st).toOriginal L hL (toModuli rho))=
       WP.V5.ActualSignedFibre.signedFibre
         (WP.V5.ActualCutFibres.representedCoreGroup
           (W0.typeData a b st).referencePeripheral L rho) R j (extendWindowTest f.val)) ∧
   ∀(_T:MulticurveTopology.{u,v,w,z} G H)(g n:ℕ)(hg:WP.Stable g n)
     (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(_hLarge:rootCap R j+2<g)(f:BorelWindowTest R j),
     ((∫X,WP.V5.OuterSigned.sourceSigned (A.model g n X) (hc g n X)
       (SB.regularity g n hg X) R j (extendWindowTest f.val) ∂wpProbability G g n)=
       fullPositiveExteriorFormula F g n R hR j hj f/(cuspVolume G g n)) ∧
     (∀(k:ℕ)(p:SlotPattern k)(h0 a:ℕ)(hr:WP.Stable h0 (a+k)),
       2*h0+a+k≤rootCap R j+2→∀E:ExteriorAllocation p g n h0 a,
         Integrable (fun y=>WP.V5.SourceLabels.exteriorPhysicalKernel p F g h0 a hr E y R hR j hj f)
           positiveLengthMeasure) ∧
     ∀(k:ℕ)(p:FullSlotPattern k)(h0 a:ℕ),
       2*h0+a+k≤rootCap R j+2→p.blocks=∅→
       ∀gen cusps:{b//b∈p.blocks}→ℕ,¬p.Admissible g n h0 a gen cusps:=by
 obtain ⟨F,hRep,hMean⟩:=exists_original_probability_positive_exterior_formula W0 S
 refine ⟨F,hRep,?_⟩
 intro T g n hg R hR j hj hLarge f
 have h:=hMean T g n hg R hR j hj hLarge f
 refine ⟨h.1.trans (congrArg (fun q:ℝ=>q/cuspVolume G g n)
   (full_positive_formula_eq F g n R hR j hj f).symm),h.2,?_⟩
 intro k p h0 a hBudget hEmpty gen cusps hAlloc
 exact FullSlotPattern.no_empty_allocation p hEmpty (rootCap R j) g n h0 a hBudget hLarge gen cusps hAlloc

end WP.V5.SourceUnbox
