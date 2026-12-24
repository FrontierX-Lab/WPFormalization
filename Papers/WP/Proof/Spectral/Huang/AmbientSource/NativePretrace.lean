import Papers.WP.Proof.Spectral.Huang.AmbientSource.PeriodizedAbelKernel
import Papers.WP.Proof.Spectral.Huang.AmbientSource.OriginalSpectralDiagonal

/-! Transport of the local pretrace expansion on the coherent Fuchsian
quotient to the physical diagonal on the original common truncation. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w d
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.AmbientSpectral

open WP.External WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Spectral WP.V5.Spectral.DetectorProof WP.V5.Spectral.HuangContinuous
open WP.V5.Spectral.ActualMeanCorrection WP.V5.Spectral.MultiplierProperties
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.CoherentLift WP.Geometry.HyperbolicModel
open Set Filter MeasureTheory Polynomial

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  {hc : CompleteAmbient A} (B : SourceBundle A hc) (W : ClassicalWPSource B)
  (g n : ℕ) (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0))

local notation "SourceSurface" => BorderedGeometry.surface (AmbientRealization.model A g n X)
local notation "SourceArea" => QuotientSurface.area SourceSurface
local notation "Lift" => sourceLift W g n hs X
local notation "Γ" => SL2Lift.group (sourceLift W g n hs X)
local notation "Native" => ActualPDE.Surface Γ
local notation "NativeArea" => ActualPDE.surfaceArea Γ
local notation "Coord" => sourceIsometry SourceSurface (hc g n X) Lift
local notation "CuspSource" => ClassicalWPTypeSource.sourceCusps (ClassicalWPSource.typeData W g n hs) X

/-- Transfer of a representative of the literal native eigenmode to its
physical L² class under the canonical area-preserving quotient isometry. -/
theorem sourceTraceEigenvector_ae_native
    (mode : SourceTraceEigenmode A B W g n hs X) (u : Native → ℂ)
    (hu : u =ᵐ[NativeArea] (mode.2.val : Native → ℂ)) :
    (sourceTraceEigenvector A B W g n hs X mode : (SourceSurface).Point → ℂ) =ᵐ[SourceArea]
      fun x => u ((Coord).symm x) := by
  let e := (Coord).toHomeomorph.toMeasurableEquiv
  let hm : MeasurePreserving e NativeArea SourceArea := sourceIsometry_area SourceSurface (hc g n X) Lift
  change ((Lp.compMeasurePreserving e.symm (hm.symm e) mode.2.val) : (SourceSurface).Point → ℂ)
    =ᵐ[SourceArea] fun x => u (e.symm x)
  filter_upwards [Lp.coeFn_compMeasurePreserving mode.2.val (hm.symm e),
    (hm.symm e).quasiMeasurePreserving.ae hu] with x hx hj
  exact hx.trans hj.symm

variable {δ : Type d} [MeasurableSpace δ] [Countable δ]
  (modes : δ → SourceTraceEigenmode A B W g n hs X)
  (E : SourceEisensteinSections A B W g n hs X)
  (b : HuangBump) (p : Polynomial ℝ)

local notation "SpectralMeasure" => normalizedFullSpectralMeasure (δ := δ) n
local notation "Weight" => sourceTracePolynomialWeight A B W g n hs X modes b p

/-- The uncut local spectral density on the coherent quotient. The
continuous sections are those of its original width-one coordinates. -/
def nativeBruinTraceDensity (u : δ → Native → ℂ) (t : δ ⊕ (Fin n × ℝ))
    (x : Native) : ℝ :=
  Complex.normSq (Sum.elim (fun j => u j x) (fun r =>
    E ((CuspSource).labels r.1) ((1/2:ℂ)+(r.2:ℂ)*Complex.I) x) t)

/-- Pointwise diagonal of Bruin's local expansion on the original
coherent surface. Its assertion is wholly before the cutoff or integration
on the physical surface. -/
def NativeBruinDiagonal (u : δ → Native → ℂ) : Prop :=
  ∀ z : ℍ,
    periodizedAbelKernel Γ (huangPolynomialTest b (Polynomial.X*p)) z z =
      ∫ t, Weight t * nativeBruinTraceDensity A B W g n hs X E u t
        (OrbitSurface.projection Γ z) ∂SpectralMeasure

/-- The normalized spectral integral uses the discrete modes with counting
measure and each width-one cusp with the entire real line. -/
theorem integral_full_spectral_measure [MeasurableSingletonClass δ]
    (f : δ ⊕ (Fin n × ℝ) → ℝ) (hf : Integrable f SpectralMeasure) :
    (∫ t, f t ∂SpectralMeasure) = (∑' j : δ, f (Sum.inl j)) +
      (1/(4*Real.pi))*∑ j : Fin n, ∫ r : ℝ, f (Sum.inr (j,r)) := by
  let einl : MeasurableEmbedding (Sum.inl : δ → δ ⊕ (Fin n × ℝ)) :=
    ⟨Sum.inl_injective,measurable_inl,fun _ h => h.inl_image⟩
  let einr : MeasurableEmbedding (Sum.inr : Fin n × ℝ → δ ⊕ (Fin n × ℝ)) :=
    ⟨Sum.inr_injective,measurable_inr,fun _ h => h.inr_image⟩
  change Integrable f (Measure.map Sum.inl Measure.count +
    Measure.map Sum.inr (normalizedEisensteinMeasure n)) at hf
  have hD : Integrable (fun j : δ => f (Sum.inl j)) Measure.count :=
    einl.integrable_map_iff.mp hf.left_of_add_measure
  have hE : Integrable (fun t : Fin n × ℝ => f (Sum.inr t))
      (normalizedEisensteinMeasure n) := einr.integrable_map_iff.mp hf.right_of_add_measure
  have hP : Integrable (fun t : Fin n × ℝ => f (Sum.inr t))
      ((Measure.count : Measure (Fin n)).prod volume) := by
    unfold normalizedEisensteinMeasure at hE
    exact (integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))
      ENNReal.ofReal_ne_top).mp hE
  rw [normalizedFullSpectralMeasure,integral_add_measure hf.left_of_add_measure hf.right_of_add_measure,
    einl.integral_map,einr.integral_map,integral_countable hD,
    integral_normalized_eisenstein n _ hP]
  simp [measureReal_def]

/-- The uncut diagonal of the ordinary local expansion in its original
separate discrete and continuous notation supplies the normalized input. -/
theorem native_bruin_diagonal_of_original_sum [MeasurableSingletonClass δ]
    (u : δ → Native → ℂ)
    (hAbs : ∀ z : ℍ, Integrable (fun t => Weight t *
      nativeBruinTraceDensity A B W g n hs X E u t (OrbitSurface.projection Γ z)) SpectralMeasure)
    (hOriginal : ∀ z : ℍ,
      periodizedAbelKernel Γ (huangPolynomialTest b (Polynomial.X*p)) z z =
        (∑' j : δ, Weight (Sum.inl j) * Complex.normSq (u j (OrbitSurface.projection Γ z))) +
        (1/(4*Real.pi))*∑ j : Fin n, ∫ r : ℝ,
          (Polynomial.X*p).eval (((traceMovingMultiplier b).f (r:ℂ)).re) *
          Complex.normSq (E ((CuspSource).labels j) ((1/2:ℂ)+(r:ℂ)*Complex.I)
            (OrbitSurface.projection Γ z))) :
    NativeBruinDiagonal A B W g n hs X modes E b p u := by
  intro z
  rw [integral_full_spectral_measure (n := n) _ (hAbs z),hOriginal z]
  simp only [nativeBruinTraceDensity,Sum.elim_inl,Sum.elim_inr,sourceTracePolynomialWeight_inr]

/-- The ordinary pretrace expansion on the native quotient implies the
exact physical diagonal input to the full trace. The supplied native
representatives are the same closed-Laplace eigenfunctions almost everywhere. -/
theorem actual_truncation_diagonal_of_native_bruin (u : δ → Native → ℂ)
    (hu : ∀ j, u j =ᵐ[NativeArea] ((modes j).2.val : Native → ℂ))
    (hBruin : NativeBruinDiagonal A B W g n hs X modes E b p u)
    (Y : ℝ) :
    ∀ᵐ x ∂SourceArea,
      (truncation A B W g n hs X Y).indicator
        (diagonalKernel SourceSurface (huangPolynomialTest b (Polynomial.X*p))) x =
      ∫ t, Weight t * sourceTraceDensity A B W g n hs X modes E Y t x ∂SpectralMeasure := by
  let e := (Coord).toHomeomorph.toMeasurableEquiv
  have hModes (j : δ) : (sourceTraceEigenvector A B W g n hs X (modes j) :
      (SourceSurface).Point → ℂ) =ᵐ[SourceArea] fun x => u j (e.symm x) :=
    sourceTraceEigenvector_ae_native A B W g n hs X (modes j) (u j) (hu j)
  filter_upwards [ae_all_iff.mpr hModes] with x hx
  let K := truncation A B W g n hs X Y
  by_cases hxK : x ∈ K
  · obtain ⟨z,_,rfl⟩ := (SourceSurface).surjective_on_domain x
    have hz : e.symm ((SourceSurface).project z) = OrbitSurface.projection Γ z := by
      apply e.injective
      rw [e.apply_symm_apply]
      exact (sourceIsometry_projection SourceSurface (hc g n X) Lift z).symm
    rw [indicator_of_mem hxK,diagonalKernel_eq_native_periodization SourceSurface (hc g n X) Lift,
      hBruin z]
    apply integral_congr_ae
    apply ae_of_all
    intro t
    change Weight t * nativeBruinTraceDensity A B W g n hs X E u t
      (OrbitSurface.projection Γ z) =
      Weight t * sourceTraceDensity A B W g n hs X modes E Y t ((SourceSurface).project z)
    apply congrArg (fun a : ℝ => Weight t * a)
    change (SourceSurface).project z ∈ truncation A B W g n hs X Y at hxK
    unfold sourceTraceDensity
    rw [indicator_of_mem hxK]
    cases t with
    | inl j =>
      exact congrArg Complex.normSq (((hx j).trans (congrArg (u j) hz)).symm)
    | inr r =>
      change Complex.normSq (E ((CuspSource).labels r.1) ((1/2:ℂ)+(r.2:ℂ)*Complex.I)
        (OrbitSurface.projection Γ z)) =
        Complex.normSq (E ((CuspSource).labels r.1) ((1/2:ℂ)+(r.2:ℂ)*Complex.I)
          (e.symm ((SourceSurface).project z)))
      rw [hz]
  · rw [indicator_of_notMem hxK]
    symm
    calc
      _ = ∫ _ : δ ⊕ (Fin n × ℝ), (0:ℝ) ∂SpectralMeasure := by
        apply integral_congr_ae
        apply ae_of_all
        intro t
        change Weight t * sourceTraceDensity A B W g n hs X modes E Y t x = 0
        change x ∉ truncation A B W g n hs X Y at hxK
        unfold sourceTraceDensity
        rw [indicator_of_notMem hxK,mul_zero]
      _ = 0 := integral_zero _ _

end WP.V5.AmbientSpectral
