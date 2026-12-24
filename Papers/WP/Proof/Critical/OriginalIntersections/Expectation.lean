import Papers.WP.Proof.Critical.OriginalIntersections.Recording
import Papers.WP.Proof.Critical.ShortIntersectingFiniteCatalog
import Papers.WP.Proof.Critical.ComplexShortConfigurationsStatement
import Papers.WP.Proof.Critical.CutUniformBoundedFamilyRate
import Papers.WP.Proof.Topology.PlanarRegions

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
universe u v w z
namespace WP.V5.Stage1.OriginalIntersections
open Set Finset WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortBorderedLoopGeometry
open WP.External.ShortBorderedPeripheralGeometry WP.Critical WP.Critical.ShortConfiguration
open MeasureTheory Filter
open scoped Classical ENNReal _root_.Topology

/-- Literal finite fibre/mask multiplicity plus one, independent of g and n. -/
def multiplicity (r : ℕ) (L : ℝ) : ℕ :=
  (cutCap r L+r*WP.Critical.PrimitivePacking.primitiveCountBound (4*Real.pi*eulerCap r L) L)^r*
    2^(2*cutCap r L)+1

theorem multiplicity_pos (r : ℕ) (L : ℝ) : 0 < multiplicity r L := by
  unfold multiplicity
  omega

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}

def majorant (T : MulticurveTopology.{u,v,w,z} G H)
    {g n : ℕ} (X : G.Moduli g n (fun _=>0)) (r : ℕ) (L : ℝ) : ℝ≥0∞ :=
  (multiplicity r L:ℝ≥0∞)*boundedComplexCutFamilyCount T (cutCap r L) (3*(r:ℝ)*L) X

variable (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T)
  (Cuts : ActualCutRealizationData A T AC.complete_domain)

include A AC Cuts

/-- CONDITIONAL ordinary geometry consumer. BG is precisely the uninhabited
ordinary convex-boundary TYPE proposal; it contains no paper count/rate field.
No standalone theorem under the unchanged old context is claimed yet. -/
theorem count_le_majorant
    (BG : ∀(B : BorderedGeometry.{u,w})(R : BoundaryRealization B),
      (intrinsicInterior B).Nonempty→PrimitiveBoundaryClassics B R ∧
        Nonempty (BorderedLoopStraighteningClassics B R) ∧ Nonempty (BorderedPeripheralClassics B R))
    {g n : ℕ} (X : G.Moduli g n (fun _=>0)) (r : ℕ) (L : ℝ)
    (hg : cutCap r L+Nat.ceil (eulerCap r L)+3≤g) :
    allShortIntersectingSimpleTupleCount T X r L ≤ majorant T X r L := by
  let BC:=fun {k}(o:T.Orbit g n k)(κ:Fin k→H.Primitive g n X)(hκ:T.orbitMem o X κ)c=>
    (BG ((Cuts.cut o X κ hκ).piece c).model ((Cuts.cut o X κ hκ).piece c).boundary (cut_piece_intrinsicInterior_nonempty (Cuts.cut o X κ hκ) c)).1
  let BLS:=fun {k}(o:T.Orbit g n k)(κ:Fin k→H.Primitive g n X)(hκ:T.orbitMem o X κ)c=>
    Classical.choice (BG ((Cuts.cut o X κ hκ).piece c).model ((Cuts.cut o X κ hκ).piece c).boundary (cut_piece_intrinsicInterior_nonempty (Cuts.cut o X κ hκ) c)).2.1
  let PP:=fun {k}(o:T.Orbit g n k)(κ:Fin k→H.Primitive g n X)(hκ:T.orbitMem o X κ)c=>
    Classical.choice (BG ((Cuts.cut o X κ hκ).piece c).model ((Cuts.cut o X κ hκ).piece c).boundary (cut_piece_intrinsicInterior_nonempty (Cuts.cut o X κ hκ) c)).2.2
  let s:=shortIntersectingSimpleTupleCatalog T X r L
  have hex : ∀γ:s,∃a : CutMaskedRecordingIndex T (cutCap r L) (3*(r:ℝ)*L) X,
      MaskedTupleRecordingGeometry T (3*(r:ℝ)*L) X
        (fun {_k} o κ hκ=>Cuts.cut o X κ hκ) (cutCap r L) (eulerCap r L) r γ.val a := by
    intro γ
    have hp:=(mem_shortIntersectingSimpleTupleCatalog T X r L γ.val).mp γ.property
    exact exists_intersecting_masked_record A T AC Cuts X BC BLS PP
      WP.Topology.PlanarJordan.classics WP.Topology.PlanarRegions.classics
      γ.val hp.1 hp.2.1 L hp.2.2.1 hp.2.2.2 hg
  choose record hgeom using hex
  have hb:=cut_masked_selected_tuple_count_le T (3*(r:ℝ)*L) X
    (fun {_k} o κ hκ=>Cuts.cut o X κ hκ) (cutCap r L) (eulerCap r L) L r s
    (fun γ hγ=>(mem_shortIntersectingSimpleTupleCatalog T X r L γ).mp hγ |>.2.2.1)
    record hgeom
  rw [allShortIntersectingSimpleTupleCount_eq_card]
  apply hb.trans
  dsimp only [majorant,boundedComplexCutFamilyCount,multiplicity]
  apply mul_le_mul'
  · exact_mod_cast Nat.le_succ
      ((cutCap r L+r*WP.Critical.PrimitivePacking.primitiveCountBound (4*Real.pi*eulerCap r L) L)^r*
        2^(2*cutCap r L))
  · exact le_rfl

/-- Full original I.3 intersecting-tuple measurable-majorant clause,
conditional only on the explicitly displayed ordinary geometry proposal.
The common constant precedes all critical cusp sequences. -/
theorem uniform_measurable_half_majorant
    (BG : ∀(B : BorderedGeometry.{u,w})(R : BoundaryRealization B),
      (intrinsicInterior B).Nonempty→PrimitiveBoundaryClassics B R ∧
        Nonempty (BorderedLoopStraighteningClassics B R) ∧ Nonempty (BorderedPeripheralClassics B R))
    (MI : MirzakhaniIntegration G H T) (r : ℕ) (L : ℝ) (hL : 0≤L)
    (c : ℝ) (hc : 0<c) :
    UniformSequenceMeasurableHalfPowerMajorant
      (fun _ _ X=>allShortIntersectingSimpleTupleCount T X r L) c := by
  have hM : 0<(multiplicity r L:ℝ):=Nat.cast_pos.mpr (multiplicity_pos r L)
  obtain ⟨C,hC,hrate⟩:=critical_boundedComplexCutFamilyCount_weighted_half_uniform_sequences T MI
    (multiplicity r L) hM (cutCap r L) (3*(r:ℝ)*L) (by positivity) c hc
  refine ⟨C,hC,fun n hn=>⟨fun _ X=>majorant T X r L,?_⟩⟩
  filter_upwards [hrate n hn,Filter.eventually_ge_atTop (cutCap r L+Nat.ceil (eulerCap r L)+3)] with g hr hg
  refine ⟨(measurable_const.mul (boundedComplexCutFamilyCount_measurable T MI _ _)).aemeasurable,
    fun X=>count_le_majorant A T AC Cuts BG X r L hg,?_⟩
  simpa only [majorant,ENNReal.ofReal_natCast] using hr

/-- The literal original half-power expectation estimate follows from the
proved measurable majorant; the ordinary BG supplier remains explicit. -/
theorem half_power_expectation
    (BG : ∀(B : BorderedGeometry.{u,w})(R : BoundaryRealization B),
      (intrinsicInterior B).Nonempty→PrimitiveBoundaryClassics B R ∧
        Nonempty (BorderedLoopStraighteningClassics B R) ∧ Nonempty (BorderedPeripheralClassics B R))
    (MI : MirzakhaniIntegration G H T) (r : ℕ) (L : ℝ) (hL : 0≤L)
    (c : ℝ) (hc : 0<c) :
    UniformSequenceHalfPowerEstimate
      (fun _ _ X=>allShortIntersectingSimpleTupleCount T X r L) c :=
  (uniform_measurable_half_majorant A T AC Cuts BG MI r L hL c hc).estimate

end WP.V5.Stage1.OriginalIntersections
