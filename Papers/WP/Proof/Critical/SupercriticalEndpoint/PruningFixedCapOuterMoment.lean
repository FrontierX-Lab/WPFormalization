import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapAttachmentOriginal
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningSingleCapOuterLaw

/-! The original Q.7 fixed-cuff mean integrated against the exact
one-waist WP outer-length marginal and original twist Jacobian. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped ENNReal

namespace WP.V5.Stage1.PruningAttachment

open WP WP.External WP.Critical WP.RandomGeometry
open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Spectral.PlanarCutoffs
open WP.V5.Stage1.PositivePlanar WP.V5.Stage1.PositivePlanar.Weighted

universe u v w z
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc} {W : ClassicalWPSource SB}
  {M : HuangBorderedModuliFamily.{u,v,w} G}

/-- Integrating the normalized physical cap moment against the true
outer marginal gives at most (Cδ) times the same original one-waist WP
count, for every original nonnegative Borel length test. -/
theorem original_fixed_cuff_attachment_outer_moment_le
    (N : ClassicalBorderedWPSource W M)
    (U : ∀ (a l : ℕ) (hs : Stable 0 (a+l+1)),
      ClassicalFixedPositivePlanarOrbitIntegration (a := a) (l := l) (N.slices.typeSource 0 (a+l+1) hs))
    (hCap : ClosedPlanarBoundaryCapping)
    (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T) :
    ∃ C : ℝ, 0 < C ∧ ∀ {g n : ℕ}, 3 ≤ g → ∀ (k : ℕ), 2 ≤ k → k ≤ n →
      ∀ (hs : Stable 0 (k+1)) (d : ℝ), d ≤ 1 →
      ∀ (φ : ℝ → ℝ≥0∞), Measurable φ →
      let I := Ioc (0 : ℝ) d
      (∫⁻ L : I,
        let μ := G.wpMeasure 0 (k+1) (carrierBoundaryLengths k (fun _ : Fin 1 => L.val))
        let F := nativeFixedCapAttachmentMajorant M k hs L.val L.property.1 d
        (φ L.val * ENNReal.ofReal (outerCapVolumeDensity (G := G) g n k L.val * L.val)) *
          (∫⁻ X, F X ∂(μ univ)⁻¹ • μ)
        ∂(volume : Measure ℝ).comap Subtype.val) ≤
        ENNReal.ofReal (C*d) * ∫⁻ X, typeSum H X k d φ ∂wpProbability G g n := by
  obtain ⟨C,hC,hBound⟩ := original_fixed_positive_cap_attachment_majorant_mean_le N U hCap
  refine ⟨C,hC,?_⟩
  intro g n hg k hk hkn hs d hd φ hφ
  let I := Ioc (0 : ℝ) d
  let ν := (volume : Measure ℝ).comap (Subtype.val : I → ℝ)
  let B (L : ℝ) := φ L * ENNReal.ofReal (outerCapVolumeDensity (G := G) g n k L * L)
  let T₀ (L : I) :=
    let μ := G.wpMeasure 0 (k+1) (carrierBoundaryLengths k (fun _ : Fin 1 => L.val))
    ∫⁻ X, nativeFixedCapAttachmentMajorant M k hs L.val L.property.1 d X ∂(μ univ)⁻¹ • μ
  change (∫⁻ L : I, B L.val * T₀ L ∂ν) ≤ _
  rw [outer_cap_length_marginal_eq T MI hg k hk hkn d φ hφ]
  have hPoint (L : I) : T₀ L ≤ ENNReal.ofReal (C*d) :=
    (hBound k hk hs L.val L.property.1 d L.property.2 hd).2
  calc
    _ ≤ ∫⁻ L : I, ENNReal.ofReal (C*d) * B L.val ∂ν := by
      apply lintegral_mono
      intro L
      change B L.val * T₀ L ≤ ENNReal.ofReal (C*d) * B L.val
      rw [mul_comm (ENNReal.ofReal (C*d))]
      exact mul_le_mul' le_rfl (hPoint L)
    _ = ENNReal.ofReal (C*d) * ∫⁻ L : I, B L.val ∂ν :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = _ := by rw [lintegral_subtype_comap measurableSet_Ioc B]

end WP.V5.Stage1.PruningAttachment
