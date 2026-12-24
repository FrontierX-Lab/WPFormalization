import Papers.WP.Proof.Local.TwoCarrierCoupledRootBudget.Guard
import Papers.WP.Proof.Local.TwoCarrierCoupledRootBudget.Nominal
import Papers.WP.Proof.Local.TwoCarrierExactWP.KernelGuard
import Papers.WP.Proof.Local.RawRootedFibre.SourceLabels
import Papers.WP.Proof.Local.FullTwoCarrierAdmissible.EmptyKernel

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.PairRootBudget
open WP.V5.Stage1.TwoCarrierExactWP WP.V5.Stage1.TrueCutRecording
open WP.V5.Stage1.JointPositiveKernel
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.ActualSignedFibre WP.V5.ActualCutFibres WP.V5.RawFibre WP.V5.GenuineChildCut
open WP.V5.Local.CutSlot WP.V5.Stage1.CutBoundary WP.V5.SourceSlotRealization WP.V5.CutEdgeReindex
open WP.V5.ActualSupportFunctor WP.V5.Stage1.JointMatching WP.V5.Stage1.PooledPair
open WP.V5.Stage1.RootedMatchingIndex WP.V5.Stage1.FullJointMatching WP.V5.Stage1.FullPairSource
open WP.V5.CutSupport WP.V5.Stage1.DisjointSourceWindow
open WP.V5.CutSupport
open WP.V5.Stage1.PairSourceWeight WP.V5.Stage1.PairSigned WP.V5.Stage1.PositivePairSource
open WP.V5.Stage1.TwoRootSkeleton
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

/-- Original joint kernel restricted only by stable connected Euler
cut data. The source root-budget restriction is absent. -/
def uncappedPositiveKernel (g:ℕ){n r k1 k2:ℕ}(p:SlotPattern (k1+k2))
    (a:(Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)))
    (e:Fin r≃Fin (Fintype.card p.Edge))(x:PositiveLengths r)
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)(f:BorelWindowTest R j)(q:BorelWindowTest S k):ℝ≥0∞:=
  if CutAdmissible (g:=g) ((twoRootSkeleton p e).cutData a.1 a.2) then
    independentPositiveKernel F p a e x R S hR hS j k hj hk f q else 0

def uncappedEmptyKernel {n r k1 k2:ℕ}(p:WP.V5.SourceUnbox.FullSlotPattern (k1+k2))(hp:p.blocks=∅)
    (h0 h1:ℕ)(cs:Fin n→Fin 2)(e:Fin r≃Fin (Fintype.card (EmptyPair p)))(g:ℕ)(x:PositiveLengths r)
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)(f:BorelWindowTest R j)(q:BorelWindowTest S k):ℝ≥0∞:=
  if CutAdmissible (g:=g) (emptyNominalCut p hp e h0 h1 cs) then
    emptyPositiveKernel F p hp h0 h1 (WP.Critical.cutCuspHistogram cs 0) (WP.Critical.cutCuspHistogram cs 1)
      (positiveLengthEquiv e.symm x) R S hR hS j k hj hk f q else 0

include hF in
/-- Both original source root-budget guards are genuinely redundant a.e.
on the SAME whole physical edge space. This is actual child-WP vanishing,
not a pullback of root-I Lebesgue null sets through repeated coordinates. -/
theorem uncapped_exterior_eq_admissible_ae {n r k1 k2:ℕ}(g:ℕ)(hg:WP.Stable g n)
    (h11:(g,n)≠(1,1))(h20:(g,n)≠(2,0))(p:SlotPattern (k1+k2))
    (a:(Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)))
    (e:Fin r≃Fin (Fintype.card p.Edge))
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)(f:BorelWindowTest R j)(q:BorelWindowTest S k):
    ∀ᵐx:PositiveLengths r ∂positiveLengthMeasure,
      uncappedPositiveKernel F g p a e x R S hR hS j k hj hk f q=
      admissiblePositiveKernel F g (pairRootCap R S j k) p a e x R S hR hS j k hj hk f q:=by
  let D:=(twoRootSkeleton p e).cutData a.1 a.2
  by_cases ha:CutAdmissible (g:=g) D
  · let beta:=WP.V5.RawFibre.sourceCuspEquiv W0 g n hg
    have hLabels:SourceLabelsAgree A hcA beta W0 hg:=fun X i=>sourceCuspEquiv_labels W0 g n hg X i
    have hh:=actual_pair_budget_guard_ae_whole A hcA W0 S0 D beta ha.1 hg hLabels h11 h20 ha.2.1 ha.2.2
      R S hR hS j k (fun z=>ENNReal.ofReal (extendWindowTest f.val z))
      (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal
      (fun z=>ENNReal.ofReal (extendWindowTest q.val z))
      (measurable_extendWindowTest q.val q.property.1).ennreal_ofReal (selectedRoots p)
    dsimp only at hh
    have hEuler:(∑v,a.1 v)+r+1=g+(Fintype.card (Vertex p)+1):=ha.2.2
    have hConn:(twoRootSkeleton p e).Connected:=ha.2.1
    have hAd:CutAdmissible (g:=g) ((twoRootSkeleton p e).cutData a.1 a.2):=ha
    filter_upwards [hh] with x hx
    have he:=nominal_actual_pair_eq_independent W0 S0 F hF p a e ha.1 x R S hR hS j k hj hk f q
    have hx':independentPositiveKernel F p a e x R S hR hS j k hj hk f q=
        if (∀i:Fin 2,2*D.genus (selectedRoots p i)+D.boundaryCount (selectedRoots p i)≤pairRootCap R S j k+2)
        then independentPositiveKernel F p a e x R S hR hS j k hj hk f q else 0:=
      he.symm.trans (hx.trans (congrArg (fun z:ℝ≥0∞=>
        if (∀i:Fin 2,2*D.genus (selectedRoots p i)+D.boundaryCount (selectedRoots p i)≤pairRootCap R S j k+2)
          then z else 0) he))
    simp only [uncappedPositiveKernel,ite_eq_left hAd,admissiblePositiveKernel,hEuler,hConn,true_and,and_true]
    exact hx' 
  · have hz (x:PositiveLengths r):
        admissiblePositiveKernel F g (pairRootCap R S j k) p a e x R S hR hS j k hj hk f q=0:=by
      by_contra hn
      exact ha (WP.V5.Stage1.TwoCarrierExactWP.kernel_forces_admissible F (pairRootCap R S j k)
        p a e x R S hR hS j k hj hk f q hn)
    have hAd:¬CutAdmissible (g:=g) ((twoRootSkeleton p e).cutData a.1 a.2):=ha
    exact Filter.Eventually.of_forall (fun x=>by simp only [uncappedPositiveKernel,ite_eq_right hAd,hz x])

include hF in
/-- The b=0 source-budget removal retains both original independent
genera and original cusp labels on their SAME physical edge measure. -/
theorem uncapped_empty_eq_admissible_ae {n r k1 k2:ℕ}(p:WP.V5.SourceUnbox.FullSlotPattern (k1+k2))
    (hp:p.blocks=∅)(h0 h1:ℕ)(cs:Fin n→Fin 2)(e:Fin r≃Fin (Fintype.card (EmptyPair p)))
    (g:ℕ)(hg:WP.Stable g n)(h11:(g,n)≠(1,1))(h20:(g,n)≠(2,0))
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)(f:BorelWindowTest R j)(q:BorelWindowTest S k):
    ∀ᵐx:PositiveLengths r ∂positiveLengthMeasure,
      uncappedEmptyKernel F p hp h0 h1 cs e g x R S hR hS j k hj hk f q=
      WP.V5.Stage1.FullPairAdmissible.emptyAdmissiblePositiveKernel F p hp h0 h1 cs e g
        (pairRootCap R S j k) x R S hR hS j k hj hk f q:=by
  let D:=emptyNominalCut p hp e h0 h1 cs
  by_cases ha:CutAdmissible (g:=g) D
  · let beta:=WP.V5.RawFibre.sourceCuspEquiv W0 g n hg
    have hLabels:SourceLabelsAgree A hcA beta W0 hg:=fun X i=>sourceCuspEquiv_labels W0 g n hg X i
    have hh:=actual_pair_budget_guard_ae_whole A hcA W0 S0 D beta ha.1 hg hLabels h11 h20 ha.2.1 ha.2.2
      R S hR hS j k (fun z=>ENNReal.ofReal (extendWindowTest f.val z))
      (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal
      (fun z=>ENNReal.ofReal (extendWindowTest q.val z))
      (measurable_extendWindowTest q.val q.property.1).ennreal_ofReal (fun i:Fin 2=>i)
    dsimp only at hh
    have hAd:CutAdmissible (g:=g) (emptyNominalCut p hp e h0 h1 cs):=ha
    filter_upwards [hh] with x hx
    have he:=nominal_empty_actual_pair_eq_kernel W0 S0 F hF p hp e h0 h1 cs ha.1 x R S hR hS j k hj hk f q
    have hx':emptyPositiveKernel F p hp h0 h1 (WP.Critical.cutCuspHistogram cs 0) (WP.Critical.cutCuspHistogram cs 1)
        (positiveLengthEquiv e.symm x) R S hR hS j k hj hk f q=
        if (∀i:Fin 2,2*D.genus i+D.boundaryCount i≤pairRootCap R S j k+2) then
          emptyPositiveKernel F p hp h0 h1 (WP.Critical.cutCuspHistogram cs 0) (WP.Critical.cutCuspHistogram cs 1)
            (positiveLengthEquiv e.symm x) R S hR hS j k hj hk f q else 0:=
      he.symm.trans (hx.trans (congrArg (fun z:ℝ≥0∞=>
        if (∀i:Fin 2,2*D.genus i+D.boundaryCount i≤pairRootCap R S j k+2) then z else 0) he))
    simp only [uncappedEmptyKernel,WP.V5.Stage1.FullPairAdmissible.emptyAdmissiblePositiveKernel,
      hAd,true_and]
    exact hx'
  · have hAd:¬CutAdmissible (g:=g) (emptyNominalCut p hp e h0 h1 cs):=ha
    exact Filter.Eventually.of_forall (fun x=>by
      simp only [uncappedEmptyKernel,WP.V5.Stage1.FullPairAdmissible.emptyAdmissiblePositiveKernel,
        hAd,false_and,ite_false])

end WP.V5.Stage1.PairRootBudget
