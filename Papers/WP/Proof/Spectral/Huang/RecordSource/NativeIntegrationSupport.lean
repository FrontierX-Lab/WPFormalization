import Papers.WP.Proof.Spectral.Huang.RecordSource.OriginalCarrierGeometry
import Papers.WP.Proof.Spectral.Huang.RecordSource.SharpRepetitionComplete
import Papers.WP.Proof.Spectral.Huang.RecordSource.EdgeSupportVolume
import Papers.WP.Proof.Spectral.Huang.Nonsimple.FibreBasics
import Papers.WP.Proof.Spectral.Huang.RecordSource.RetainedCoefficientSum

/-! The two printed orbital integration formulas and the support control
of their actual native WP carrier fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open scoped BigOperators
universe u v w z

namespace WP.V5.Spectral.RecordsProof
open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral.RetainedProof
open Real MeasureTheory

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  {A : AmbientRealization H} {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W₀ : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W₀)
  (M : HuangBorderedModuliFamily.{u, v, w} G) (N : NativeBorderedFamilySource Slices M)

include N in
/-- Bounds for the actual normalized carrier fibre, using only the narrow
ordinary intrinsic-fibre result on this same marked bordered family. -/
theorem native_source_fibre_control :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (h a k : ℕ) (hs : Stable h (a + k)), 1 ≤ k →
      ∀ (p : CarrierPattern k) (f : ℝ → ℝ) (T B : ℝ), HuangTest f T B →
        let ψ (y : p.Edge → ℝ) :=
          huangCarrierFibre G M h a k hs (p.slotLengths y) f T
        Measurable ψ ∧
        (∀ y, |ψ y| ≤ K * (carrierComplexity h a k : ℝ) * (1 + T) * exp T * sourceSupNorm f) ∧
        (∀ y, (2 * T < ∑ i, p.slotLengths y i ∨ 2 * T / π < (carrierComplexity h a k : ℝ)) →
          ψ y = 0) ∧
        volume (edgeSupport p T) ≤ ENNReal.ofReal ((1 + 2 * T) ^ k) ∧
        volume (edgeSupport p T) ≠ ⊤ := by
  obtain ⟨K, hK, hSource⟩ :=
    WP.V5.Stage1.NonsimpleFunctional.Classical.intrinsic_fibre_source W₀ Slices M N
  refine ⟨K, hK, ?_⟩
  intro h a k hs hk p f T B hf
  have hTest := huang_test_source_norm f T B hf
  obtain ⟨hMeas, hBound⟩ := hSource h a k hs hk f T _ hTest
  have hZero (y : p.Edge → ℝ) (hy : ¬ ∀ e, 0 < y e) :
      huangCarrierFibre G M h a k hs (p.slotLengths y) f T = 0 := by
    have hx : ¬ ∀ i, 0 < p.slotLengths y i := by
      intro hi
      apply hy
      intro e
      obtain ⟨i, he⟩ := slotLengths_surjective_values p y e
      rw [← he]
      exact hi i
    rw [huangCarrierFibre, dite_eq_right hx]
  refine ⟨hMeas.comp p.slotLengths_continuous.measurable, ?_, ?_,
    edge_support_volume p T hf.1, edge_support_volume_ne_top p T hf.1⟩
  · intro y
    by_cases hy : ∀ e, 0 < y e
    · exact (hBound _ (p.slotLengths_positive y hy)).2.1
    · dsimp only
      rw [hZero y hy, abs_zero]
      have hK₀ : 0 ≤ K := by linarith
      have hT := hf.1
      have hf₀ := hTest.2.1
      positivity
  · intro y hOff
    by_cases hy : ∀ e, 0 < y e
    · obtain ⟨_, _, hLen, hComplexity⟩ := hBound _ (p.slotLengths_positive y hy)
      exact hOff.elim hLen hComplexity
    · exact hZero y hy

variable (Top : MulticurveTopology.{u, v, w, z} G H)
  (MI : MirzakhaniIntegration G H Top) (AC : AmbientCurveCompatibility A Top)

include MI N AC in
/-- The two original J.5(d) orbital integration identities hold on the same
WP surface throughout the source range g ≥ 3, at every support length. The
additional whole-carrier exclusion is used only for the summed identity. -/
theorem original_huang_native_orbital_integrations
    {g n : ℕ} (hg : 3 ≤ g) (f : ℝ → ℝ) (T B : ℝ) (hf : HuangTest f T B) :
    let hst : Stable g n := by unfold Stable; omega
    Integrable (fun X => SimpleOneEdge.originalSimpleOrbital H (g := g) (n := n) X f T)
      (wpProbability G g n) ∧
    (∫ X, SimpleOneEdge.originalSimpleOrbital H (g := g) (n := n) X f T
      ∂wpProbability G g n) = huangSimpleIntegral G g n f ∧
    (∀ (h a k : ℕ) (hs : Stable h (a + k)), 1 ≤ k →
      Integrable (TypedCarrier.originalWPFixedCarrierOrbital A hc W₀ hst h a k f T)
        (wpProbability G g n) ∧
      (∫ X, TypedCarrier.originalWPFixedCarrierOrbital A hc W₀ hst h a k f T X
        ∂wpProbability G g n) = huangCarrierIntegral G M g n h a k hs f T) ∧
    (T < π * ((g : ℝ) - 1 + (n : ℝ) / 2) →
      Integrable (fun X => huangPrimitiveOrbital H X f T) (wpProbability G g n) ∧
      huangOrbitalExpectation G H g n f T = huangSimpleIntegral G g n f +
        ∑ q : HuangCarrierTypes T,
          huangCarrierIntegral G M g n q.val.1 q.val.2.1 q.val.2.2 q.property.2.1 f T) := by
  obtain ⟨hSimple, hSimpleEq⟩ := SimpleOneEdge.actual_original_simple_orbital_integral_J14
    Top MI (n := n) hg f T B hf
  have hNotTwo : (g, n) ≠ (2, 0) := fun h => by
    have := congrArg Prod.fst h
    omega
  refine ⟨hSimple, hSimpleEq, ?_, ?_⟩
  · intro h a k hs hk
    exact TypedCarrier.original_wp_fixed_carrier_integral_J15 A hc W₀ Slices M N Top
      (by unfold Stable; omega) hNotTwo h a k hs hk f T B hf
  · exact TypedCarrier.actual_original_orbital_formula_of_native_cuts A hc W₀ Slices M N Top MI
      hg (AC.simple_iff g n) f T B hf

include MI in
/-- The actual carrier integrals identify the retained coefficient with the
same inverse-genus coefficient for every truncation order and test cutoff. -/
theorem original_huang_native_retained_coefficient
    (AC₀ : AmbientCurveCompatibility A Top) (S : SourceBundle A AC₀.complete_domain)
    (W : ClassicalWPSource S)
    (D : ClassicalBorderedSlices W) (M₀ : HuangBorderedModuliFamily.{u, v, w} G)
    (N₀ : NativeBorderedFamilySource D M₀)
    (n R j : ℕ) (f : ℝ → ℝ) (T B : ℝ)
    (hj : 1 ≤ j) (hjR : j ≤ R) (hf : HuangTest f T B) :
    actualSimpleCoefficient G n R j f +
        ∑ q : HuangCarrierTypes T,
          (((q.val.2.2.val.factorial : ℕ) : ℝ)⁻¹ * ∑ p : CarrierPattern q.val.2.2,
            ∫ y, huangCarrierFibre G M₀ q.val.1 q.val.2.1 q.val.2.2 q.property.2.1
                (p.slotLengths y) f T *
              retainedKernelCoefficient G p n q.val.1 q.val.2.1 R j (p.slotLengths y)) =
      CriticalCountProof.actualLimitCoefficients G H j n f := by
  let C := TypedCarrier.originalHuangCarrierGeometryOfNativeCuts A AC₀.complete_domain
    W D M₀ N₀ Top MI AC₀.simple_iff
  exact NormalBorderedRetained.actual_finite_coefficient_eq_canonical G H C S W ⟨D, N₀⟩
    n R j f T B hj hjR hf

end WP.V5.Spectral.RecordsProof
