import Papers.WP.Proof.Local.CarrierCountEnvelope.Actual

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.CountEnvelope
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.GenuineChildCut
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
open WP.Geometry.HyperbolicCusps WP.V5.Stage1.CarrierCount WP.V5.Stage1.BoundedCarrierCount
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  (T : MulticurveTopology.{u,v,w,z} G H) (hcA : CompleteAmbient A)
  {SB : SourceBundle A hcA} (W0 : ClassicalWPSource SB) (S0 : ClassicalBorderedSlices W0)
include T S0

/-- A genuine measurable envelope for ALL supporting-piece creators on the
SAME actual moduli space, with its linear WP probability mean. The source
cusp catalogue and its label dictionary are produced internally. This is
positive compact n/g and large genus only, not whole source W6 variance. -/
theorem bounded_physical_carrier_measurable_envelope_positive_compact
    (Amax W ell U : ℝ) (hW : 0≤W) (hell : 0<ell) (hLU : ell≤U) :
    ∃(C : ℝ) (N0 : ℕ),0<C ∧ 3≤N0 ∧ ∀(g n : ℕ) (_hstable : WP.Stable g n),
      N0≤g → (n : ℝ)/(g : ℝ)∈Icc ell U →
      ∃E : G.Moduli g n (fun _=>0)→ℝ≥0∞,Measurable E ∧
        (∀(X : G.Moduli g n (fun _=>0))
          (SP : SupportingPieceClassics (A.model g n X) (hcA g n X)),
          (Nat.card (PhysicalBoundedCarrier (A.model g n X) (hcA g n X) SP Amax W) : ℝ≥0∞)≤E X) ∧
        (∫⁻X,E X ∂wpProbability G g n)≤ENNReal.ofReal (C*(g : ℝ)) :=by
  obtain ⟨C,N0,hC,hN0,hBound⟩:=WP.V5.Stage1.RootedOrbitLinear.actual_all_orders_positive_compact_linear P G H T
    (WP.V5.Stage1.JointTopology.eulerCap Amax) W ell U hW hell hLU
  refine ⟨C,max 3 N0,hC,le_max_left _ _,?_⟩
  intro g n hstable hg hd
  have hg3 : 3≤g:=(le_max_left _ _).trans hg
  have hgp : (0 : ℝ)<g:=by exact_mod_cast (show 0<g by omega)
  have hn : 1≤n:=by
    have hh : 0<(n : ℝ):=(mul_pos hell hgp).trans_le ((le_div_iff₀ hgp).mp hd.1)
    exact_mod_cast hh
  let beta:=WP.V5.RawFibre.sourceCuspEquiv W0 g n hstable
  have hLabels : SourceLabelsAgree A hcA beta W0 hstable:=
    fun X i=>WP.V5.RawFibre.sourceCuspEquiv_labels W0 g n hstable X i
  let E : G.Moduli g n (fun _=>0)→ℝ≥0∞:=fun X=>
    ∑r∈Finset.range (WP.V5.Stage1.JointTopology.eulerCap Amax+3),
      (r.factorial : ℝ≥0∞)⁻¹ * ∑o : T.Orbit g n r,
        actualOrderedRootCount A hcA (T.cut o) W beta
          (WP.V5.Stage1.JointTopology.eulerCap Amax) X
  obtain ⟨hMeas,hLaw⟩:=actual_catalogue_envelope_probability_integral A T hcA W0 S0
    hstable hn beta hLabels
    (by intro he;have:=congrArg Prod.fst he;omega)
    (by intro he;have:=congrArg Prod.fst he;omega) Amax W
  refine ⟨E,hMeas,?_,?_⟩
  · intro X SP
    exact WP.V5.Stage1.PhysicalCount.actual_physical_count_le_catalogue A T hcA W beta X Amax SP
  · rw [hLaw]
    exact hBound g n ((le_max_right _ _).trans hg) hd

end WP.V5.Stage1.CountEnvelope
