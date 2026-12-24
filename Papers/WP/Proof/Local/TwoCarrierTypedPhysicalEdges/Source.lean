import Papers.WP.Proof.Local.TwoCarrierTypedPhysicalEdges.Global

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.PairTypedEdges
open WP.V5.CutEdgeReindex
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.Stage1.PairTypedWP
open WP.V5.RawFibre WP.V5.ActualSignedFibre WP.V5.ActualCutFibres WP.V5.GenuineChildCut
open WP.V5.SourceSlotRealization WP.V5.Local.CutSlot WP.V5.CutSupport
open WP.V5.Stage1.JointMatching WP.V5.Stage1.PooledPair WP.V5.Stage1.JointPositiveKernel
open WP.V5.Stage1.FullJointMatching WP.V5.SourceUnbox
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hcA : CompleteAmbient A}
  {SB : SourceBundle A hcA} (W0 : ClassicalWPSource SB) (S0 : ClassicalBorderedSlices W0)
/-- ONE actual represented source family precedes every genus,
ordered carrier type, bounded test and physical window in the exact
printed WP probability formula. No moment/disintegration field is assumed. -/
theorem exists_actual_fixed_types_printed_probability:
    ∃F:FibreFamily G,
      (∀(g n:ℕ)(st:WP.Stable g n)(L:Fin n→ℝ)(hL:∀i,0≤L i)
        (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
        (rho:MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
        F g n st L hL R hR j hj f ((S0.typeSource g n st).toOriginal L hL (toModuli rho))=
          signedFibre (representedCoreGroup (W0.typeData g n st).referencePeripheral L rho)
            R j (extendWindowTest f.val)) ∧
      (∀(_T:MulticurveTopology.{u,v,w,z} G H)
        (g n:ℕ)(hs:WP.Stable g n)(_h11:(g,n)≠(1,1))(_h20:(g,n)≠(2,0))
        (k1 k2:ℕ)(tg ta:Fin 2→ℕ)
        (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
        (f:BorelWindowTest R j)(q:BorelWindowTest S k),
      let beta:=sourceCuspEquiv W0 g n hs
      (∫⁻X,originalTypedPairSum (SB:=SB) A hcA beta hs k1 k2 tg ta R S j k
        (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
        (fun a=>ENNReal.ofReal (extendWindowTest q.val a)) X ∂wpProbability G g n)=
      (ENNReal.ofReal (cuspVolume G g n))⁻¹*
        printedAllocationIntegral F g n (DisjointSourceWindow.pairRootCap R S j k) k1 k2 tg ta
          (DisjointSourceWindow.pairCurveWindow R S j k) R S hR hS j k hj hk f q):=by
  obtain ⟨F,hRep,_hAll⟩:=exists_actual_fixed_types_WP_expansion.{u,v,w,z} W0 S0
  refine ⟨F,hRep,?_⟩
  intro T g n hs h11 h20 k1 k2 tg ta R S hR hS j k hj hk f q
  exact original_typed_probability_eq_printed_box W0 S0 F hRep T g n hs (sourceCuspEquiv W0 g n hs)
    (fun X i=>sourceCuspEquiv_labels W0 g n hs X i)
    h11 h20 k1 k2 tg ta R S hR hS j k hj hk f q

end WP.V5.Stage1.PairTypedEdges
