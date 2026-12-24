import Papers.WP.Proof.Local.TwoCarrierUncappedHistogram.Kernels
import Papers.WP.Proof.Local.FullTwoCarrierPhysical.CuspFibres
import Papers.WP.Proof.Local.TwoCarrierHistogram.Admissible

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.PairUncappedHist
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
open WP.V5.Stage1.PairRootBudget WP.V5.Stage1.PairHistogram WP.V5.Stage1.FullPairPhysical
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

include hF in
/-- A feasible ORIGINAL labelled-cusp histogram inherits the genuine
whole common-edge budget removal, without projecting a root null set. -/
theorem exterior_histogram_guard_ae {n r k1 k2:ℕ}(g:ℕ)(hg:WP.Stable g n)
    (h11:(g,n)≠(1,1))(h20:(g,n)≠(2,0))(p:SlotPattern (k1+k2))
    (e:Fin r≃Fin (Fintype.card p.Edge))(h:Fin (Fintype.card (Vertex p)+1)→ℕ)
    (a:Fin (Fintype.card (Vertex p)+1)→₀ℕ)(ha:a.sum (fun _ m=>m)=n)
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)(f:BorelWindowTest R j)(q:BorelWindowTest S k):
    ∀ᵐx:PositiveLengths r ∂positiveLengthMeasure,
      uncappedHistogramKernel F g p e h a x R S hR hS j k hj hk f q=
      histogramAdmissiblePositiveKernel F g (pairRootCap R S j k) p e h a x R S hR hS j k hj hk f q:=by
  obtain ⟨cs,hcs⟩:=exists_original_cusp_labels n _ a ha
  have hh:=uncapped_exterior_eq_admissible_ae W0 S0 F hF g hg h11 h20 p (h,cs) e
    R S hR hS j k hj hk f q
  filter_upwards [hh] with x hx
  have hu:=exterior_labels_eq_histogram F g p e h cs x R S hR hS j k hj hk f q
  have hv:=admissible_kernel_eq_histogram F g (pairRootCap R S j k) p e h x R S hR hS j k hj hk f q cs
  rw [hcs] at hu hv
  exact hu.symm.trans (hx.trans hv)

include hF in
theorem empty_histogram_guard_ae {n r k1 k2:ℕ}(p:WP.V5.SourceUnbox.FullSlotPattern (k1+k2))
    (hp:p.blocks=∅)(h0 h1:ℕ)(a:Fin 2→₀ℕ)(ha:a.sum (fun _ m=>m)=n)
    (e:Fin r≃Fin (Fintype.card (EmptyPair p)))(g:ℕ)(hg:WP.Stable g n)
    (h11:(g,n)≠(1,1))(h20:(g,n)≠(2,0))
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)(f:BorelWindowTest R j)(q:BorelWindowTest S k):
    ∀ᵐx:PositiveLengths r ∂positiveLengthMeasure,
      uncappedEmptyHistogramKernel F p hp h0 h1 a e g x R S hR hS j k hj hk f q=
      emptyHistogramAdmissibleKernel F p hp h0 h1 a e g (pairRootCap R S j k) x R S hR hS j k hj hk f q:=by
  obtain ⟨cs,hcs⟩:=exists_original_cusp_labels n 2 a ha
  have hh:=uncapped_empty_eq_admissible_ae W0 S0 F hF p hp h0 h1 cs e g hg h11 h20
    R S hR hS j k hj hk f q
  filter_upwards [hh] with x hx
  have hu:=empty_labels_eq_histogram F p hp h0 h1 cs e g x R S hR hS j k hj hk f q
  have hv:=empty_admissible_eq_histogram F p hp h0 h1 e g (pairRootCap R S j k) x R S hR hS j k hj hk f q cs
  rw [hcs] at hu hv
  exact hu.symm.trans (hx.trans hv)

end WP.V5.Stage1.PairUncappedHist
