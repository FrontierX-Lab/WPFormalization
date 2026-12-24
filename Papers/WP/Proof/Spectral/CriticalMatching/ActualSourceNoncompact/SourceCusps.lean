import Papers.WP.Proof.Geometry.CompactConvexNoParabolic
import Papers.WP.Proof.Geometry.ActualConvexDomainQuotientSurface
import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.AtlasPrimitive
import Papers.WP.Proof.Spectral.WeilPetersson.SourceSpectralAdapters
import Papers.WP.Proof.Spectral.Huang.Mean.SequenceMeanRates

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w
namespace WP.V5.Stage1.ActualSourceNoncompact
open Set Filter
open scoped UpperHalfPlane MatrixGroups _root_.Topology
open WP.External WP.External.HyperbolicPacking WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain

/-- An actual normalized cusp generator contradicts the genuine positive
compact-quotient displacement gap. It is not a numerical cusp assertion. -/
theorem actual_cusp_atlas_not_compact (Γ:Subgroup SL(2,ℝ))
    [DiscreteTopology Γ][IsCancelSMul Γ ℍ](C:Cusps.CuspAtlas Γ)(j:Fin C.count) :
    ¬IsCompact (univ:Set (ActualPDE.Surface Γ)) := by
  intro hcompact
  have hp:=CuspFourier.atlas_generator_primitive Γ C j
  have hq:IsCompact (imageDomain Γ univ):=by rwa [imageDomain_univ]
  have htrace:=nonidentity_abs_trace_gt_two Γ univ UpperHalfPlane.I
    (univInvariant Γ) univGeodesicallyConvex (mem_univ _) hq (C.generator j) hp.1
  exact (ne_of_gt htrace) hp.2.1

/-- The actual WP label is mapped to the SAME atlas and SAME sourceLift
already used by the actual differential operator. No spin equality is needed. -/
theorem actual_source_cusp_not_compact {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}{hc:CompleteAmbient A}
    {B:SourceBundle A hc}(W:ClassicalWPSource B)(g n:ℕ)(hs:WP.Stable g n)
    (X:G.Moduli g n (fun _=>0))(hn:0<n) :
    ¬IsCompact (univ:Set (ActualPDE.Surface (sourceLift W g n hs X).group)) := by
  let C:LabelledCuspGeometry (B.group g n hs X) n:=(W.typeData g n hs).sourceCusps X
  let :DiscreteTopology C.lift.group:=C.discrete
  let :IsCancelSMul C.lift.group ℍ:=C.free
  change ¬IsCompact (univ:Set (ActualPDE.Surface C.lift.group))
  exact actual_cusp_atlas_not_compact C.lift.group C.atlas (C.labels ⟨0,hn⟩)

/-- Positive critical density internally supplies the exact eventual actual
noncompactness premise of the localized lower-count theorem, for every stable
surface, on its original fixed operator. Closed finite prefixes are allowed. -/
theorem critical_actual_source_eventually_noncompact {P:WP.PsiTheory}
    {G:WeilPeterssonGeometry.{u,v} P}{H:HyperbolicCurveGeometry.{u,v,w} G}
    {A:AmbientRealization H}{hc:CompleteAmbient A}{B:SourceBundle A hc}
    (W:ClassicalWPSource B)(n:ℕ→ℕ)(c:ℝ)(hc0:0<c)
    (hn:Tendsto (fun g:ℕ=>(n g:ℝ)/Real.sqrt g) atTop (𝓝 c)) :
    ∀ᶠg in atTop,∀(hs:WP.Stable g (n g))(X:G.Moduli g (n g) (fun _=>0)),
      ¬IsCompact (univ:Set (ActualPDE.Surface (sourceLift W g (n g) hs X).group)) := by
  filter_upwards [WP.V5.Spectral.CriticalMeanProof.sequence_cusps_positive (fun g=>g) n c hc0 hn]
    with g hg
  intro hs X
  exact actual_source_cusp_not_compact W g (n g) hs X (by omega)

end WP.V5.Stage1.ActualSourceNoncompact
