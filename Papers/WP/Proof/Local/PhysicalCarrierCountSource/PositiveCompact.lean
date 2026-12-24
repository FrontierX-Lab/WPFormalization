import Papers.WP.Proof.Local.RootedOrbitLinear.Probability
import Papers.WP.Proof.Local.RawRootedFibre.SourceLabels

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.CarrierCountSource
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

/-- Original source cusp labels internally provide the SAME coherent cusp
catalogue and its exact label dictionary. No externally chosen beta or label-
agreement assumption remains; all physical carriers and parameters are unchanged. -/
theorem bounded_physical_carrier_count_source_positive_compact
    (Amax W ell U : ℝ) (hW : 0≤W) (hell : 0<ell) (hLU : ell≤U) :
    ∃ (C : ℝ) (N0 : ℕ),0<C ∧ 3≤N0 ∧ ∀(g n : ℕ) (_hg : WP.Stable g n),
      N0≤g → (n : ℝ)/(g : ℝ)∈Icc ell U →
      ∀SP : ∀X : G.Moduli g n (fun _=>0),SupportingPieceClassics (A.model g n X) (hcA g n X),
      (∫⁻X,(Nat.card (PhysicalBoundedCarrier (A.model g n X) (hcA g n X) (SP X) Amax W) : ℝ≥0∞)
        ∂wpProbability G g n)≤ENNReal.ofReal (C*(g : ℝ)) := by
  obtain ⟨C,N0,hC,hN0,hb⟩ := RootedOrbitLinear.actual_bounded_physical_carrier_count_positive_compact_linear
    A T hcA W0 S0 Amax W ell U hW hell hLU
  refine ⟨C,N0,hC,hN0,?_⟩
  intro g n hg hN hd SP
  let beta := WP.V5.RawFibre.sourceCuspEquiv W0 g n hg
  have hLabels : SourceLabelsAgree A hcA beta W0 hg :=
    fun X i =>WP.V5.RawFibre.sourceCuspEquiv_labels W0 g n hg X i
  exact hb g n hg hN hd beta hLabels SP

end WP.V5.Stage1.CarrierCountSource
