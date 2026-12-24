import Papers.WP.Proof.Local.ParameterWindowLaw.ActualFactorial
import Papers.WP.Proof.Local.FiniteDensityLaw.Sequence
import Papers.WP.Proof.Local.SourceRootLengthSupport.Terminal
import Papers.WP.Proof.Geometry.NativeQuotientGeometry.Complete
import Mathlib.Topology.Order.LiminfLimsup

/-! The exact factorial limit and supremum-test limsup in revised Appendix
W.11 on the literal finite-positive-density WP source. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3500000
universe v w z
open Set MeasureTheory Filter
open scoped Topology ENNReal

namespace WP.V5.Local.FiniteDensityLaw
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.SurfaceRooting
open WP.V5.Local.Representation
open WP.V5.Local.SpatialInversion
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.Local.Factorial WP.V5.Local.Factorial.TVProof WP.V5.Local.ParameterLaw
open WP.V5.RawFibre WP.V5.RootLength

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
  {H : HyperbolicCurveGeometry.{0,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}

private theorem tendsto_unit_test_error_sup {R : ℝ} {j : ℕ}
    (e : ℕ → BorelWindowTest R j → ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      ∀ f : BorelWindowTest R j, (∀ a, |f.val a| ≤ 1) → |e k f| ≤ ε) :
    Tendsto (fun k => sSup {b : ℝ | ∃ f : BorelWindowTest R j,
      (∀ a, |f.val a| ≤ 1) ∧ b = |e k f|}) atTop (𝓝 0) := by
  let f₀ : BorelWindowTest R j := ⟨fun _ => 0, measurable_const, ⟨0, le_rfl, by simp⟩⟩
  have h₀ : ∀ a, |f₀.val a| ≤ 1 := by simp [f₀]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h (ε / 2) (by positivity)] with k hk
  let U : Set ℝ := {b | ∃ f : BorelWindowTest R j, (∀ a, |f.val a| ≤ 1) ∧ b = |e k f|}
  have hU : |e k f₀| ∈ U := ⟨f₀, h₀, rfl⟩
  have hbound : ∀ b ∈ U, b ≤ ε / 2 := by
    rintro _ ⟨f, hf, rfl⟩
    exact hk f hf
  have hpos : 0 ≤ sSup U := (abs_nonneg _).trans (le_csSup ⟨_, hbound⟩ hU)
  change dist (sSup U) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hpos]
  exact (csSup_le ⟨_, hU⟩ hbound).trans_lt (by linarith)

/-- The revised (W.11) for the literal finite-positive-density source.
The supremum ranges over all unit-bounded Borel tests on the actual window,
with the same three-term limit functional and the same resulting random group.
The stronger zero limsup gives the printed `C d²` bound for every `0 < d ≤ R`. -/
theorem exists_actual_factorial_limit_w11 (SB : SourceBundle A hc)
    (W0 : ClassicalWPSource SB) (S : ClassicalBorderedSlices W0) :
    ∃ F : FibreFamily G,
      (∀ (a b : ℕ) (st : WP.Stable a b) (L : Fin b → ℝ) (hL : ∀ i, 0 ≤ L i)
        (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j)
        (rho : WP.V5.Local.BorderedWP.MarkedRepresentation (W0.typeData a b st).referencePeripheral L),
        F a b st L hL R hR j hj f
          ((S.typeSource a b st).toOriginal L hL (WP.V5.Local.BorderedWP.toModuli rho)) =
          WP.V5.ActualSignedFibre.signedFibre
            (WP.V5.ActualCutFibres.representedCoreGroup
              (W0.typeData a b st).referencePeripheral L rho) R j (extendWindowTest f.val)) ∧
      ∀ (T : MulticurveTopology.{0,v,w,z} G H) (_MI : MirzakhaniIntegration G H T)
        (gs ns : ℕ → ℕ) (hs : ∀ k, WP.Stable (gs k) (ns k)),
        Tendsto gs atTop atTop →
        ∀ lam : ℝ, 0 < lam → Tendsto (fun k => (ns k : ℝ) / (gs k : ℝ)) atTop (𝓝 lam) →
        ∃ η : Measure SurfaceGroup, IsProbabilityMeasure η ∧
          (∀ q : PSL2, η.map (fun Gamma => reframedSurface Gamma q) = η) ∧
          ∀ (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j),
            (∀ f : BorelWindowTest R j, (∀ a, |f.val a| ≤ 1) →
              (∫ a, extendWindowTest f.val a ∂expectedFactorialMeasure
                (η.map (fun Gamma => primitiveConfigurationExact Gamma R)) j) =
                fullPrintedLimitFunctional F lam R hR j hj f) ∧
            let error (k : ℕ) : ℝ := sSup {b : ℝ | ∃ f : BorelWindowTest R j,
              (∀ a, |f.val a| ≤ 1) ∧
              b = |prelimitWindowIntegral SB (gs k) (ns k) (hs k) R j f.val -
                fullPrintedLimitFunctional F lam R hR j hj f|}
            limsup error atTop = 0 ∧ ∃ c : ℝ, 0 < c ∧
              ∀ d : ℝ, 0 < d → d ≤ R → limsup error atTop ≤ c*d^2 := by
  obtain ⟨F, hRep, hMean⟩ := exists_actual_full_printed_mean_model (SB := SB) W0 S SB
  refine ⟨F, hRep, ?_⟩
  intro T MI gs ns hs hg lam hlam hd
  have hpos (k : ℕ) : G.wpMeasure (gs k) (ns k) (fun _ => 0) univ ≠ 0 := by
    intro hz
    have hP := (WP.V5.Local.ParabolicMean.source_wp_probability (G := G) (gs k) (ns k) (hs k)).measure_univ
    simp [wpProbability,hz] at hP
  obtain ⟨η, hη, hInv, hPrim, _, _⟩ := actual_finite_density_group_limit
    SB W0 S T MI gs ns hs hpos hg lam hlam hd WP.V5.Stage1.NativeQuotient.quotientClassicalGeometry
  refine ⟨η, hη, hInv, ?_⟩
  intro R hR j hj
  have hUniform (ε : ℝ) (hε : 0 < ε) : ∀ᶠ k in atTop,
      ∀ f : BorelWindowTest R j, (∀ a, |f.val a| ≤ 1) →
      |prelimitWindowIntegral SB (gs k) (ns k) (hs k) R j f.val -
        fullPrintedLimitFunctional F lam R hR j hj f| ≤ ε := by
    obtain ⟨N, hN⟩ := hMean T MI gs ns hs hg lam hlam hd R hR j hj ε hε
    filter_upwards [eventually_ge_atTop N] with k hk using hN k hk
  refine ⟨?_, ?_⟩
  · intro f hf
    let : IsProbabilityMeasure η := hη
    apply actual_factorial_reference_eq_real
      (fun k => surfaceRootedWPLaw SB (gs k) (ns k) (hs k))
      (fun k => surfaceRootedWPLaw_isProbability SB (gs k) (ns k) (hs k) (hpos k))
      η R j (hPrim R) f.val f.property.1 (fun a => by simpa only [Real.norm_eq_abs] using hf a)
    have hLimit : Tendsto (fun k => prelimitWindowIntegral SB (gs k) (ns k) (hs k) R j f.val)
        atTop (𝓝 (fullPrintedLimitFunctional F lam R hR j hj f)) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [hUniform (ε / 2) (by positivity)] with k hk
      simpa only [Real.dist_eq] using (hk f hf).trans_lt (by linarith : ε / 2 < ε)
    simpa only [source_expected_factorial_eq_prelimit, prelimitWindowIntegral] using hLimit
  · dsimp only
    have hzero := (tendsto_unit_test_error_sup _ hUniform).limsup_eq
    refine ⟨hzero, 1, zero_lt_one, fun d hd _ => ?_⟩
    rw [hzero]
    positivity

end WP.V5.Local.FiniteDensityLaw
