import Papers.WP.Proof.Local.OverlapNormalized.Source

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups Classical ENNReal Pointwise
namespace WP.V5.Stage1.OverlapNormalized
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.FixedTuple WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.GenuineChildCut WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
open WP.V5.Stage1.OverlapSpatial
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  (T : MulticurveTopology.{u,v,w,z} G H) (hcA : CompleteAmbient A)
  {SB : SourceBundle A hcA} (W0 : ClassicalWPSource SB) (S0 : ClassicalBorderedSlices W0)
include T S0

/-- Literal bounded Borel tests on the ORIGINAL K_R^j, zero-extended by
the canonical source definition. C precedes ALL test sizes and tests, giving
exact C*testBound^2/g for the normalized overlap second-moment contribution. -/
theorem original_window_overlap_second_moment_envelope_positive_compact
    (FH : FixedFrameHaarGeometry) (R : ℝ) (hR : 0≤R) (j : ℕ) (hj : 1≤j)
    (ell U : ℝ) (hell : 0<ell) (hLU : ell≤U) :
    ∃(C : ℝ) (N0 : ℕ),0<C ∧ 3≤N0 ∧ ∀(g n : ℕ) (hstable : WP.Stable g n),
      N0≤g → (n : ℝ)/(g : ℝ)∈Icc ell U → ∀Ctest : ℝ,0≤Ctest →
      ∃Z : G.Moduli g n (fun _=>0)→ℝ≥0∞,Measurable Z ∧
        (∀SP : ∀X : G.Moduli g n (fun _=>0),SupportingPieceClassics (A.model g n X) (hcA g n X),
          ∀f : WindowTuple R j→ℝ,Measurable f → (∀a,‖f a‖≤Ctest) →
          ∀X : G.Moduli g n (fun _=>0),
            ((area (SB.group g n hstable X) univ)^2)⁻¹*
              sourceOverlapIntegral (A.model g n X) (hcA g n X) (SB.regularity g n hstable X)
                (SP X) R j (fun a b=>ENNReal.ofReal ‖extendWindowTest f a*extendWindowTest f b‖)≤Z X) ∧
        (∫⁻X,Z X ∂wpProbability G g n)≤ENNReal.ofReal (C*Ctest^2/(g : ℝ)):=by
  obtain ⟨C,N0,hC,hN0,hBound⟩:=original_normalized_overlap_measurable_envelope_positive_compact
    A T hcA W0 S0 FH R hR j hj ell U hell hLU
  refine ⟨C,N0,hC,hN0,?_⟩
  intro g n hstable hg hd Ctest hCtest
  obtain ⟨Z,hZ,hDom,hMean⟩:=hBound g n hstable hg hd (Ctest^2) (sq_nonneg _)
  refine ⟨Z,hZ,?_,hMean⟩
  intro SP f hf hfb X
  have hm:=measurable_extendWindowTest f hf
  have hF : Measurable (Function.uncurry
      (fun a b=>ENNReal.ofReal ‖extendWindowTest f a*extendWindowTest f b‖)):=
    ((hm.comp measurable_fst).mul (hm.comp measurable_snd)).norm.ennreal_ofReal
  have hFb (a b : Fin j→PSL2) :
      ENNReal.ofReal ‖extendWindowTest f a*extendWindowTest f b‖≤ENNReal.ofReal (Ctest^2):=by
    apply ENNReal.ofReal_le_ofReal
    rw [norm_mul,pow_two]
    exact mul_le_mul (extendWindowTest_bound f Ctest hCtest hfb a)
      (extendWindowTest_bound f Ctest hCtest hfb b) (norm_nonneg _) hCtest
  exact hDom SP _ hF hFb X

end WP.V5.Stage1.OverlapNormalized
