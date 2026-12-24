import Papers.WP.Proof.Local.TwoCarrierTypedWhole.Integral

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.PairTypedWhole
open WP.V5.CutEdgeReindex
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicCusps WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
open WP.V5.Stage1.PairTypedWP
open WP.V5.RawFibre WP.V5.ActualSignedFibre WP.V5.ActualCutFibres WP.V5.GenuineChildCut
open WP.V5.SourceSlotRealization WP.V5.Local.CutSlot WP.V5.CutSupport
open WP.V5.Stage1.JointMatching WP.V5.Stage1.PooledPair WP.V5.Stage1.JointPositiveKernel
open WP.V5.Stage1.FullJointMatching WP.V5.SourceUnbox
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hcA : CompleteAmbient A}
  {SB : SourceBundle A hcA} (W0 : ClassicalWPSource SB) (S0 : ClassicalBorderedSlices W0)
  (F : FibreFamily G)
  (hF : ∀(g n : ℕ)(st : WP.Stable g n)(L : Fin n→ℝ)(hL : ∀i,0≤L i)
    (R : ℝ)(hR : 0≤R)(j : ℕ)(hj : 0<j)(f : BorelWindowTest R j)
    (rho : MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
    F g n st L hL R hR j hj f ((S0.typeSource g n st).toOriginal L hL (toModuli rho))=
      signedFibre (representedCoreGroup (W0.typeData g n st).referencePeripheral L rho)
        R j (extendWindowTest f.val))

include hF in
/-- The original fixed-type physical probability moment equals its
printed integral on the WHOLE common positive edge orthant. Root guards
remain explicit, and no signed moment is asserted by this NN theorem. -/
theorem original_typed_probability_eq_printed_whole (T:MulticurveTopology.{u,v,w,z} G H)
    (g n:ℕ)(hs:WP.Stable g n)(h11:(g,n)≠(1,1))(h20:(g,n)≠(2,0))
    (k1 k2:ℕ)(tg ta:Fin 2→ℕ)
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k):
    let beta:=sourceCuspEquiv W0 g n hs
    (∫⁻X,originalTypedPairSum (SB:=SB) A hcA beta hs k1 k2 tg ta R S j k
      (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
      (fun a=>ENNReal.ofReal (extendWindowTest q.val a)) X ∂wpProbability G g n)=
    (ENNReal.ofReal (cuspVolume G g n))⁻¹*
      wholePrintedAllocationIntegral F g n (DisjointSourceWindow.pairRootCap R S j k) k1 k2 tg ta
        R S hR hS j k hj hk f q:=by
  let beta:=sourceCuspEquiv W0 g n hs
  have hLabels:SourceLabelsAgree A hcA beta W0 hs:=fun X i=>sourceCuspEquiv_labels W0 g n hs X i
  exact (WP.V5.Stage1.PairTypedEdges.original_typed_probability_eq_printed_box W0 S0 F hF T g n hs
    beta hLabels h11 h20 k1 k2 tg ta R S hR hS j k hj hk f q).trans
    (congrArg (fun z:ℝ≥0∞=>(ENNReal.ofReal (cuspVolume G g n))⁻¹*z)
      (whole_allocation_eq_box W0 S0 F hF T g n (DisjointSourceWindow.pairRootCap R S j k)
        hs h11 h20 tg ta R S hR hS j k hj hk f q).symm)

/-- ONE original source family precedes every stable source, ordered
carrier type, positive order and bounded test in the whole-orthant formula. -/
theorem exists_actual_fixed_types_probability_whole:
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
        wholePrintedAllocationIntegral F g n (DisjointSourceWindow.pairRootCap R S j k) k1 k2 tg ta
          R S hR hS j k hj hk f q):=by
  obtain ⟨F,hRep,_hAll⟩:=WP.V5.Stage1.PairTypedEdges.exists_actual_fixed_types_printed_probability.{u,v,w,z} W0 S0
  refine ⟨F,hRep,?_⟩
  intro T g n hs h11 h20 k1 k2 tg ta R S hR hS j k hj hk f q
  exact original_typed_probability_eq_printed_whole W0 S0 F hRep T g n hs h11 h20
    k1 k2 tg ta R S hR hS j k hj hk f q

end WP.V5.Stage1.PairTypedWhole
