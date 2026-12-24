import Papers.WP.Proof.Local.PatternKernel.SlotAverage
import Papers.WP.Proof.Local.PatternKernel.SlotIntegral
import Papers.WP.Proof.Local.PatternKernel.Complete
import Papers.WP.Proof.Local.PatternKernel.UniformGenus
import Papers.WP.Proof.Local.SourceSignedCutIntegral.Complete

/-! The SAME original source signed WP expectation, now genuinely expanded
through ALL actual compatible source-pattern matches. Full orbit/edge factors
remain explicit for the later nominal grouping. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.PatternKernel
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.RawFibre WP.V5.RecoveredSigned WP.V5.CutEdgeReindex WP.V5.SlotMatching
open WP.V5.Local.CutSlot WP.V5.SourceSlotRealization WP.V5.SlotQuotient WP.Critical
open WP.V5.GenuineChildCut
open WP.V5.NativeRootBudget WP.V5.CutSupport WP.V5.ActualSlots WP.V5.SignedCutIntegral
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}(F:FibreFamily G)
 (T:MulticurveTopology.{u,v,w,z} G H)(g n:ℕ)(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)
 (hLarge:rootCap R j+2<g)

/-- Literal full-pattern case integrand on the original physical box.
Every genus/cusp map, edge bijection and rooted whole matching remains
in the finite sum. One r! and the SAME full orientation index remain. -/
def fullPatternCase (f:BorelWindowTest R j)(q:CutCase T g n R j)
 (x:PositiveLengths q.1.val) : ℝ :=
 (caseCoefficient T g n R j q).toReal*
   ∑c:Fin (T.cut q.2).components,if hc:legitimateRoot (T.cut q.2) (rootCap R j) c then
     let he:=legitimateExterior (T.cut q.2) (rootCap R j) g
       (T.cut_connected q.2) (T.cut_euler q.2) hLarge c hc
     let _:=allNominalMatchingFintype (k:=slotCount (T.cut q.2) c)
       (T.cut q.2) c he (T.cut_connected q.2) hc.1
     ((slotCount (T.cut q.2) c).factorial:ℝ)⁻¹*
       ∑M:Σp:SlotPattern (slotCount (T.cut q.2) c),NominalMatching (T.cut q.2) c p,
         nominalSignedKernel (T.cut q.2) c M.1 (T.cut_stable q.2) M.2 F
           x.val (fun i=>(x.property i).le) R hR j hj f
   else 0

variable {A:AmbientRealization H}{hc:CompleteAmbient A}{SB:SourceBundle A hc}
 (W0:ClassicalWPSource SB)(S:ClassicalBorderedSlices W0)
 (hF:∀(a b:ℕ)(st:WP.Stable a b)(L:Fin b→ℝ)(hL:∀i,0≤L i)
   (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
   (rho:MarkedRepresentation (W0.typeData a b st).referencePeripheral L),
   F a b st L hL R hR j hj f
     ((S.typeSource a b st).toOriginal L hL (toModuli rho))=
     WP.V5.ActualSignedFibre.signedFibre
       (WP.V5.ActualCutFibres.representedCoreGroup
         (W0.typeData a b st).referencePeripheral L rho) R j (extendWindowTest f.val))

include hF in
/-- Pointwise identity to the already proved actual signed case, before
using global integrability or interchanging any signed infinite sum. -/
theorem fullPatternCase_eq_actual (f:BorelWindowTest R j)(q:CutCase T g n R j)
 (x:PositiveLengths q.1.val) :
 fullPatternCase F T g n R hR j hj hLarge f q x=
   caseSigned F T g n R hR j hj f q x := by
 unfold fullPatternCase caseSigned signedRootWPValue
 rw [mul_assoc,Finset.sum_mul]
 congr 1
 apply Finset.sum_congr rfl
 intro c _hc
 by_cases hroot:legitimateRoot (T.cut q.2) (rootCap R j) c
 · simp only [dite_eq_left hroot,ite_eq_left hroot]
   exact actual_all_pattern_slot_average W0 S F hF (T.cut q.2) c
     (legitimateExterior (T.cut q.2) (rootCap R j) g
       (T.cut_connected q.2) (T.cut_euler q.2) hLarge c hroot)
     (T.cut_connected q.2) hroot.1 (canonicalLab (T.cut q.2) c) (T.cut_stable q.2)
     x.val (fun i=>(x.property i).le) R hR j hj f
 · simp only [dite_eq_right hroot,ite_eq_right hroot,zero_mul]

/-- Original actual signed WP expectation with the ALL-pattern matching
sum, all cases genuinely integrable. The same actual family is produced
before every pattern and test. Full index and ordered-edge r! stay visible. -/
theorem exists_original_signed_wp_all_pattern_cases :
    ∃F:FibreFamily G,
      (∀(g n:ℕ)(st:WP.Stable g n)(L:Fin n→ℝ)(hL:∀i,0≤L i)
        (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
        (rho:MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
        F g n st L hL R hR j hj f
          ((S.typeSource g n st).toOriginal L hL (toModuli rho))=
          WP.V5.ActualSignedFibre.signedFibre
            (WP.V5.ActualCutFibres.representedCoreGroup
              (W0.typeData g n st).referencePeripheral L rho) R j (extendWindowTest f.val)) ∧
      ∀(T:MulticurveTopology.{u,v,w,z} G H)(g n:ℕ)(hg:WP.Stable g n),
        (g,n)≠(1,1)→(g,n)≠(2,0)→
        ∀(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(hLarge:rootCap R j+2<g)(f:BorelWindowTest R j),
        (∀q:CutCase T g n R j,
          Integrable (fullPatternCase F T g n R hR j hj hLarge f q)
            (caseMeasure T g n R j q)) ∧
        (∫X,WP.V5.OuterSigned.sourceSigned (A.model g n X) (hc g n X)
          (SB.regularity g n hg X) R j (extendWindowTest f.val)
            ∂G.wpMeasure g n (fun _=>0))=
          ∑q:CutCase T g n R j,∫x,
            fullPatternCase F T g n R hR j hj hLarge f q x ∂caseMeasure T g n R j q := by
 obtain ⟨F,hRep,hLaw⟩:=exists_actual_source_signed_cut_integrals W0 S
 refine ⟨F,hRep,?_⟩
 intro T g n hg h11 h20 R hR j hj hLarge f
 have law:=hLaw T g n hg h11 h20 R hR j hj hLarge f
 have eq(q:CutCase T g n R j)(x:PositiveLengths q.1.val):
   fullPatternCase F T g n R hR j hj hLarge f q x=
     caseSigned F T g n R hR j hj f q x:=
   fullPatternCase_eq_actual F T g n R hR j hj hLarge W0 S hRep f q x
 refine ⟨fun q=>(law.1 q).congr (Filter.Eventually.of_forall (fun x=>(eq q x).symm)),?_⟩
 calc
  _=∑q:CutCase T g n R j,∫x,caseSigned F T g n R hR j hj f q x
     ∂caseMeasure T g n R j q:=law.2
  _=_:=Finset.sum_congr rfl (fun q _hq=>integral_congr_ae
    (Filter.Eventually.of_forall (fun x=>(eq q x).symm)))

end WP.V5.PatternKernel
