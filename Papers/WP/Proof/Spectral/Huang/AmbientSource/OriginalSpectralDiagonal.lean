import Papers.WP.Proof.Spectral.Huang.AmbientSource.ActualHuangPolynomial
import Papers.WP.Proof.Spectral.Huang.AmbientSource.RetainedEisenstein
import Papers.WP.Proof.Spectral.Huang.AmbientSource.WeightedSpectralParseval
import Papers.WP.Proof.Spectral.WeilPetersson.SourceSpectralAdapters
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! The original local spectral expansion gives the full physical Hilbert
diagonal through the genuine cutoff, the original complete native eigenmodes,
and the original labelled Eisenstein sections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w d i

namespace WP.V5.AmbientSpectral

open WP.External WP.External.HyperbolicPacking WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Spectral WP.V5.Spectral.DetectorProof WP.V5.Spectral.HuangContinuous
open WP.V5.Spectral.ActualMeanCorrection WP.V5.Spectral.MultiplierProperties
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open Set MeasureTheory Polynomial
open scoped ComplexConjugate

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  {hc : CompleteAmbient A} (B : SourceBundle A hc) (W : ClassicalWPSource B)
  (g n : ℕ) (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0))

local notation "SourceSurface" => BorderedGeometry.surface (AmbientRealization.model A g n X)
local notation "SourceArea" => QuotientSurface.area SourceSurface

/-- An eigenmode of the literal native closed Laplacian, with its real
eigenvalue. This index also permits the zero mode and embedded eigenvalues. -/
abbrev SourceTraceEigenmode : Type :=
  let l := sourceLift W g n hs X
  let hG := ActualOperator.closedDifferentialGraph_singleValued l.group
  Σ ell : ℝ, ↥(PartialSpectral.eigenspace (ActualOperator.laplacian l.group hG) ell)

def sourceTraceEigenvector (mode : SourceTraceEigenmode A B W g n hs X) :
    Lp ℂ 2 SourceArea :=
  sourceNativeL2Equiv SourceSurface (hc g n X) (sourceLift W g n hs X) mode.2.val

section SpectralCoordinates

variable {δ : Type d} [MeasurableSpace δ]
  (modes : δ → SourceTraceEigenmode A B W g n hs X)

def normalizedFullSpectralMeasure (n : ℕ) : Measure (δ ⊕ (Fin n × ℝ)) :=
  Measure.map Sum.inl Measure.count + Measure.map Sum.inr (normalizedEisensteinMeasure n)

def sourceTraceEnergy : δ ⊕ (Fin n × ℝ) → ℝ :=
  Sum.elim (fun j => (modes j).1) (fun t => 1/4+t.2^2)

variable (E : SourceEisensteinSections A B W g n hs X)
  (hE : ∀ j r, Continuous (actualEisensteinOnSource A B W g n hs X E j r))
  (Y : ℝ) (hY : 1 ≤ Y)

def sourceTraceColumn : δ ⊕ (Fin n × ℝ) → Lp ℂ 2 SourceArea :=
  Sum.elim
    (fun j => actualTruncationCutoff A B W g n hs X Y hY
      (sourceTraceEigenvector A B W g n hs X (modes j)))
    (fun t => retainedEisensteinVector A B W g n hs X E Y hY t.1 t.2 (hE t.1 t.2))

def sourceTraceDensity : δ ⊕ (Fin n × ℝ) → (SourceSurface).Point → ℝ :=
  fun t => (truncation A B W g n hs X Y).indicator (fun x =>
    Complex.normSq (Sum.elim
      (fun j => sourceTraceEigenvector A B W g n hs X (modes j) x)
      (fun z => actualEisensteinOnSource A B W g n hs X E z.1 z.2 x) t))

omit [MeasurableSpace δ] in
theorem sourceTraceDensity_nonneg (t : δ ⊕ (Fin n × ℝ)) (x : (SourceSurface).Point) :
    0 ≤ sourceTraceDensity A B W g n hs X modes E Y t x := by
  classical
  unfold sourceTraceDensity
  by_cases hx : x ∈ truncation A B W g n hs X Y
  · rw [indicator_of_mem hx]
    exact Complex.normSq_nonneg _
  · rw [indicator_of_notMem hx]

private theorem physical_lp_norm_sq (v : Lp ℂ 2 SourceArea) :
    ‖v‖^2 = ∫ x, Complex.normSq (v x) ∂SourceArea := by
  have hInner : inner ℂ v v = ((∫ x, Complex.normSq (v x) ∂SourceArea : ℝ):ℂ) := by
    rw [L2.inner_def,← integral_complex_ofReal]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change inner ℂ (v x) (v x) = (Complex.normSq (v x) : ℂ)
      rw [RCLike.inner_apply,Complex.mul_conj]
  have hReal := congrArg Complex.re hInner
  rw [inner_self_eq_norm_sq_to_K] at hReal
  change (((‖v‖:ℝ):ℂ)^(2:ℕ)).re = ((∫ x, Complex.normSq (v x) ∂SourceArea : ℝ):ℂ).re at hReal
  rwa [← Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_re] at hReal

/-- The source Hilbert norm is the integral of the same physical squared
complex magnitude. -/
theorem source_lp_norm_sq_integral (v : Lp ℂ 2 SourceArea) :
    ‖v‖^2 = ∫ x, Complex.normSq (v x) ∂SourceArea :=
  physical_lp_norm_sq A g n X v

omit [MeasurableSpace δ] in
theorem sourceTraceColumn_norm_sq (t : δ ⊕ (Fin n × ℝ)) :
    ‖sourceTraceColumn A B W g n hs X modes E hE Y hY t‖^2 =
      ∫ x, sourceTraceDensity A B W g n hs X modes E Y t x ∂SourceArea := by
  classical
  cases t with
  | inl j =>
    let f := sourceTraceEigenvector A B W g n hs X (modes j)
    let K := truncation A B W g n hs X Y
    let χ := actualTruncationCutoff A B W g n hs X Y hY
    change ‖χ f‖^2 = ∫ x, K.indicator (fun y => Complex.normSq (f y)) x ∂SourceArea
    rw [physical_lp_norm_sq A g n X]
    apply integral_congr_ae
    filter_upwards [actualTruncationCutoff_coe A B W g n hs X Y hY f] with x hx
    change (χ f) x = K.indicator f x at hx
    rw [hx]
    by_cases h : x ∈ K
    · rw [indicator_of_mem h,indicator_of_mem h]
    · rw [indicator_of_notMem h,indicator_of_notMem h]
      exact Complex.normSq_zero
  | inr t =>
    change ‖retainedEisensteinVector A B W g n hs X E Y hY t.1 t.2 (hE t.1 t.2)‖^2 =
      ∫ x, (truncation A B W g n hs X Y).indicator
        (fun y => Complex.normSq (actualEisensteinOnSource A B W g n hs X E t.1 t.2 y)) x ∂SourceArea
    rw [integral_indicator (actual_truncation_area A B W g n hs X Y hY).1]
    exact retainedEisensteinVector_norm_sq A B W g n hs X E Y hY t.1 t.2 (hE t.1 t.2)

end SpectralCoordinates

private theorem hilbert_basis_index_countable {V κ : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [TopologicalSpace.SeparableSpace V] (basis : HilbertBasis κ ℂ V) :
    Countable κ := by
  let E := fun j => Metric.ball (basis j) (1/2)
  apply Pairwise.countable_of_isOpen_disjoint (s := E) ?_
    (fun _ => Metric.isOpen_ball) (fun j => ⟨basis j,Metric.mem_ball_self (by norm_num)⟩)
  intro j k hjk
  have hOrth : inner ℂ (basis j) (basis k) = 0 := basis.orthonormal.2 hjk
  have hn : inner ℂ (basis j) (-basis k) = 0 := by rw [inner_neg_right,hOrth,neg_zero]
  have hSq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (basis j) (-basis k) hn
  simp only [norm_neg,basis.orthonormal.1] at hSq
  have hDist : 1 ≤ dist (basis j) (basis k) := by
    rw [dist_eq_norm,sub_eq_add_neg]
    apply (sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 1) (norm_nonneg _)).mp
    nlinarith only [hSq]
  apply Set.disjoint_left.mpr
  intro z hzj hzk
  have hLeft : dist z (basis j) < 1/2 := hzj
  have hRight : dist z (basis k) < 1/2 := hzk
  have hTriangle := dist_triangle (basis j) z (basis k)
  rw [dist_comm (basis j) z] at hTriangle
  linarith only [hDist,hTriangle,hLeft,hRight]


section FullTrace

variable {δ : Type d} [MeasurableSpace δ] [MeasurableSingletonClass δ] [Countable δ]
  (modes : δ → SourceTraceEigenmode A B W g n hs X)
  (E : SourceEisensteinSections A B W g n hs X)
  (hE : ∀ j r, Continuous (actualEisensteinOnSource A B W g n hs X E j r))
  (hn : 1 ≤ n) (b : HuangBump) (L : ℝ) (Q : ℕ) (p : Polynomial ℝ)
  (hY : 1 ≤ truncationHeight L Q)

local notation "Y" => truncationHeight L Q
local notation "SpectralMeasure" => normalizedFullSpectralMeasure (δ := δ) n
local notation "Columns" => sourceTraceColumn A B W g n hs X modes E hE Y hY
local notation "Density" => sourceTraceDensity A B W g n hs X modes E Y
local notation "χ" => actualTruncationCutoff A B W g n hs X Y hY
local notation "T" => actualHuangPolynomial A B W g n hs X hn b p
def sourceTracePolynomialWeight (t : δ ⊕ (Fin n × ℝ)) : ℝ :=
  (Polynomial.X*p).eval
    (laplaceValue (traceMovingMultiplier b) (sourceTraceEnergy A B W g n hs X modes t))

local notation "Weight" => sourceTracePolynomialWeight A B W g n hs X modes b p

private theorem real_multiplier_at_abs (m : HuangMultiplier) (r : ℝ) :
    m.f ((|r|:ℝ):ℂ) = m.f (r:ℂ) := by
  rcases le_total 0 r with hr | hr
  · rw [abs_of_nonneg hr]
  · rw [abs_of_nonpos hr]
    have hConj : conj (m.f (r:ℂ)) = m.f (((-r : ℝ) : ℂ)) := by
      change conj (∫ u : ℝ, (m.h u:ℂ)*Complex.exp (-Complex.I*(r:ℂ)*(u:ℂ))) =
        ∫ u : ℝ, (m.h u:ℂ)*Complex.exp (-Complex.I*((-r:ℝ):ℂ)*(u:ℂ))
      rw [← integral_conj]
      apply integral_congr_ae
      exact ae_of_all _ fun u => by
        simp only [map_mul,map_neg,Complex.conj_I,Complex.conj_ofReal,
          ← Complex.exp_conj,Complex.ofReal_neg]
        congr 1
        congr 1
        ring
    exact hConj.symm.trans ((RCLike.conj_eq_iff_im (K := ℂ)).mpr (f_real_im_zero m r))

omit [MeasurableSpace δ] [MeasurableSingletonClass δ] [Countable δ] in
theorem sourceTracePolynomialWeight_inr (j : Fin n) (r : ℝ) :
    Weight (Sum.inr (j,r)) =
      (Polynomial.X*p).eval (((traceMovingMultiplier b).f (r:ℂ)).re) := by
  change (Polynomial.X*p).eval (laplaceValue (traceMovingMultiplier b) (1/4+r^2)) = _
  rw [laplaceValue,laplaceParameter_of_ge _ (by linarith only [sq_nonneg r]),
    add_sub_cancel_left,Real.sqrt_sq_eq_abs,real_multiplier_at_abs]

/-- The two ordinary local source identities yield the full physical
Hilbert diagonal for any spatial Hilbert basis. The weights and the kernel are the original polynomial, and the
normalized spectral measure keeps the entire real Eisenstein line. -/
theorem actual_huang_full_diagonal_of_pretrace
    {ι : Type i} (basis : HilbertBasis ι ℂ (Lp ℂ 2 SourceArea))
    (hColumn : AEStronglyMeasurable Columns SpectralMeasure)
    (hJoint : Integrable (fun t : (δ ⊕ (Fin n × ℝ)) × (SourceSurface).Point =>
      Weight t.1 * Density t.1 t.2) ((SpectralMeasure).prod SourceArea))
    (hParseval : ∀ v : Lp ℂ 2 SourceArea,
      inner ℂ v (χ (T (χ v))) =
        ((∫ t, Weight t * ‖inner ℂ (Columns t) v‖^2 ∂SpectralMeasure : ℝ):ℂ))
    (hPretrace : ∀ᵐ x ∂SourceArea,
      (truncation A B W g n hs X Y).indicator
        (diagonalKernel SourceSurface (huangPolynomialTest b (Polynomial.X*p))) x =
          ∫ t, Weight t * Density t x ∂SpectralMeasure) :
    HasSum (fun j => inner ℂ (basis j) (χ (T (χ (basis j)))))
      ((actualTrace A B W g n hs X b Q p L : ℝ):ℂ) := by
  let l := sourceLift W g n hs X
  let e := sourceNativeL2Equiv SourceSurface (hc g n X) l
  let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  let : TopologicalSpace.SeparableSpace (ActualPDE.L2Space l.group) := inferInstance
  let : TopologicalSpace.SeparableSpace (Lp ℂ 2 SourceArea) :=
    e.surjective.denseRange.separableSpace e.continuous
  let : Countable ι := hilbert_basis_index_countable basis
  let : IsFiniteMeasure SourceArea := ⟨lt_top_iff_ne_top.mpr (QuotientSurface.finite_area SourceSurface)⟩
  let : SFinite SpectralMeasure := by
    unfold normalizedFullSpectralMeasure normalizedEisensteinMeasure
    infer_instance
  have hEnergy : Measurable (sourceTraceEnergy A B W g n hs X modes) := by
    unfold sourceTraceEnergy
    exact Measurable.sumElim (measurable_of_countable _) (by fun_prop)
  have hWeight : AEStronglyMeasurable Weight SpectralMeasure :=
    (((Polynomial.X*p).continuous.comp (laplaceValue_continuous (traceMovingMultiplier b))).measurable.comp
      hEnergy).aestronglyMeasurable
  have h := hasSum_diagonal_of_local_spectral_expansion basis SpectralMeasure SourceArea
    Columns Weight Density hColumn hWeight (sourceTraceDensity_nonneg A B W g n hs X modes E Y)
    (sourceTraceColumn_norm_sq A B W g n hs X modes E hE Y hY) hJoint
    (fun j => inner ℂ (basis j) (χ (T (χ (basis j))))) _ (fun j => hParseval (basis j)) hPretrace
  rw [integral_indicator (actual_truncation_area A B W g n hs X Y hY).1] at h
  exact h

end FullTrace
end WP.V5.AmbientSpectral
