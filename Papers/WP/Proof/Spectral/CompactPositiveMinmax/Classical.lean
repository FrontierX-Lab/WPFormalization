import Papers.WP.Proof.Spectral.CompactPositiveMinmax.BasisMinmax
import Math.Analysis.CompactPositiveMinmax.CompactMassSpectral
import Papers.WP.Proof.Spectral.CompactPositiveMinmax.CompactMass
import Papers.WP.Proof.Spectral.CompactPositiveMinmax.MassDensity
import Papers.WP.Proof.Spectral.CompactPositiveMinmax.SmoothModes
import Papers.WP.Proof.Spectral.CompactPositiveMinmax.HarmonicConstants

noncomputable section
set_option autoImplicit false
open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace

namespace WP.V5.Spectral.CompactPositiveMinmax.Classical
open WP.Analysis.CompactMinmax WP.V5.Geometry.ConformalNormal WP.V5.MeasuredGeometry
open WP.V5.Spectral.NormalWeakH1 WP.V5.Spectral.NetLowCount

private theorem zero_mode_indices_unique (X : ProperPointedMeasured) [CompactSpace X]
    [ConnectedSpace X] (W : SmoothRealization X) {ι : Type*} (b : HilbertBasis ι ℝ (SurfaceL2 X))
    (a : ι → ℝ) (f : ι → C(X, ℝ)) (hS : ∀ i, IsSmoothRealFunction X W.toConformalRealization (f i))
    (hE : ∀ i p, positiveLaplacianValue X W.toConformalRealization (f i) p = a i * f i p)
    (hRep : ∀ i, (b i : X → ℝ) =ᵐ[X.measure] (f i : X → ℝ)) :
    ∀ i j, a i = 0 → a j = 0 → i = j := by
  classical
  let G := W.toConformalRealization
  let _ := normal_area_isOpenPosMeasure X G
  have hMass : 0 < (X.measure univ).toReal := by
    exact ENNReal.toReal_pos ((isOpen_univ.measure_ne_zero X.measure ⟨X.root, mem_univ X.root⟩))
      (measure_ne_top _ _)
  have hConstant (i : ι) (hi : a i = 0) : ∃ c : ℝ, c ≠ 0 ∧ (b i : X → ℝ) =ᵐ[X.measure] fun _ => c := by
    have hZero (p : X) : positiveLaplacianValue X G (f i) p = 0 :=
      (hE i p).trans (by rw [hi, zero_mul])
    obtain ⟨c, hc⟩ := compact_normal_harmonic_constant X G (hS i) hZero
    have hBI : (b i : X → ℝ) =ᵐ[X.measure] (fun _ => c) := (hRep i).mono (fun p hp => hp.trans (hc p))
    refine ⟨c, ?_, hBI⟩
    intro h0
    have hZero : (b i : X → ℝ) =ᵐ[X.measure] (0 : X → ℝ) :=
      hBI.mono (fun p hp ↦ hp.trans h0)
    have hL : b i = 0 := Lp.ext (hZero.trans (Lp.coeFn_zero ℝ 2 X.measure).symm)
    simpa [hL] using b.orthonormal.1 i
  intro i j hi hj
  by_contra hij
  obtain ⟨c, hc, hci⟩ := hConstant i hi
  obtain ⟨d, hd, hdj⟩ := hConstant j hj
  have hCross : ⟪b i, b j⟫_ℝ = (X.measure univ).toReal * (c * d) := by
    rw [L2.inner_def]
    calc
      _ = ∫ _ : X, c * d ∂X.measure := by
        apply integral_congr_ae
        filter_upwards [hci, hdj] with p hcp hdp
        simp [hcp, hdp, RCLike.inner_apply, mul_comm]
      _ = _ := by simp [integral_const, smul_eq_mul, Measure.real]
  have hOrtho : ⟪b i, b j⟫_ℝ = 0 := b.orthonormal.2 hij
  rw [hCross] at hOrtho
  exact (mul_ne_zero hMass.ne' (mul_ne_zero hc hd)) hOrtho

/-- The original inclusive compact weak-H¹ positive min–max statement on the
actual connected smooth measured carrier, with its original trial space. -/
theorem compact_weak_h1_positive_minmax : CompactWeakH1PositiveMinmaxTarget := by
  intro X _ _ W T _ Dx Dy hWeak hDetect s _ hRayleigh
  let G := W.toConformalRealization
  let j := compactNormalMass X G
  obtain ⟨ι, b, w, a, hMass, ha, hForm⟩ := compact_mass_has_shifted_form_basis j
    (compactNormalMass_isCompactOperator X G) (compactNormalMass_denseRange X G) (compactNormalMass_norm_le X G)
  have hMode (i : ι) (q : compactNormalFormSpace X G) :
      ⟪w i, q⟫_ℝ = (a i + 1) * ⟪j (w i), j q⟫_ℝ := by
    rw [hMass i]
    exact hForm i q
  have hRep (i : ι) := compact_form_mode_smooth_representative X W (w i) (a i) (hMode i)
  choose f hS hE hf using hRep
  have hB (i : ι) : (b i : X → ℝ) =ᵐ[X.measure] (f i : X → ℝ) := by
    have he : (j (w i) : X → ℝ) =ᵐ[X.measure] (f i : X → ℝ) := hf i
    rwa [hMass i] at he
  have hZero := zero_mode_indices_unique X W b a f hS hE hB
  exact positive_minmax_of_actual_form_basis X W b w a ha hZero hMass hForm f hS hE hB
    T Dx Dy hWeak hDetect hRayleigh

end WP.V5.Spectral.CompactPositiveMinmax.Classical
