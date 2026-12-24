import Papers.WP.Proof.Spectral.Huang.AmbientSource.RankOneDiagonalTrace
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Integral.Prod
import Papers.WP.Proof.Spectral.Huang.AmbientSource.FiniteSpectrumDiagonal
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Papers.WP.Proof.Spectral.Huang.AmbientSource.CutoffOperator
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.SpecificLimits.Basic


noncomputable section
set_option autoImplicit false

open MeasureTheory Set
open scoped BigOperators ENNReal Function

namespace WP.V5.AmbientSpectral

variable {X : Type*} [MeasurableSpace X]

/-- The normalized double integral of a kernel on one cell approximates its
diagonal integral when the kernel varies by at most δ in each row on the cell. -/
theorem norm_kernel_cell_diagonal_error (ν : Measure X) [IsFiniteMeasure ν]
    (K : X → X → ℂ) (δ : ℝ)
    (hRow : ∀ᵐ x ∂ν, Integrable (K x) ν ∧ ∀ᵐ y ∂ν, ‖K x y - K x x‖ ≤ δ)
    (hOuter : Integrable (fun x => ∫ y, K x y ∂ν) ν)
    (hDiagonal : Integrable (fun x => K x x) ν) :
    ‖(ν.real univ)⁻¹ • (∫ x, ∫ y, K x y ∂ν ∂ν) - ∫ x, K x x ∂ν‖ ≤
      δ * ν.real univ := by
  by_cases hν : 0 < ν.real univ
  · let m := ν.real univ
    let row (x : X) := ∫ y, K x y ∂ν
    let error (x : X) := row x - m • K x x
    have hErr : ∀ᵐ x ∂ν, ‖error x‖ ≤ δ * m := by
      filter_upwards [hRow] with x hx
      have h := norm_integral_le_of_norm_le_const hx.2
      rw [integral_sub hx.1 (integrable_const (K x x)), integral_const] at h
      exact h
    have hI : ‖∫ x, error x ∂ν‖ ≤ (δ * m) * m := norm_integral_le_of_norm_le_const hErr
    have hRearrange :
        m⁻¹ • (∫ x, row x ∂ν) - ∫ x, K x x ∂ν = m⁻¹ • (∫ x, error x ∂ν) := by
      change _ = m⁻¹ • (∫ x, row x - m • K x x ∂ν)
      have hScaled : Integrable (fun x => m • K x x) ν := hDiagonal.smul m
      have hScale : (∫ x, m • K x x ∂ν) = m • ∫ x, K x x ∂ν := integral_smul m _
      rw [integral_sub hOuter hScaled, hScale, smul_sub, smul_smul,
        inv_mul_cancel₀ hν.ne', one_smul]
    change ‖m⁻¹ • (∫ x, row x ∂ν) - ∫ x, K x x ∂ν‖ ≤ δ * m
    rw [hRearrange, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hν)]
    calc
      _ ≤ m⁻¹ * ((δ * m) * m) := mul_le_mul_of_nonneg_left hI (inv_nonneg.mpr hν.le)
      _ = δ * m := by field_simp [hν.ne']
  · have h0 : ν.real univ = 0 := le_antisymm (le_of_not_gt hν) measureReal_nonneg
    have hn := Measure.measure_univ_eq_zero.mp ((measureReal_eq_zero_iff (μ := ν) (s := univ)).mp h0)
    subst ν
    simp

/-- Summing the cell estimates yields a bound for the difference between
the finite cell trace of the kernel and its original diagonal integral. -/
theorem norm_kernel_partition_diagonal_error_on {J : Type*} [Fintype J] {C : Set X}
    (μ : Measure X) [IsFiniteMeasure μ] (cells : J → Set X)
    (hMeasurable : ∀ j, MeasurableSet (cells j))
    (hDisjoint : Pairwise (Disjoint on cells)) (hCover : (⋃ j, cells j) = C)
    (K : X → X → ℂ) (δ : ℝ)
    (hRow : ∀ j, ∀ᵐ x ∂(μ.restrict (cells j)), Integrable (K x) (μ.restrict (cells j)) ∧
      ∀ᵐ y ∂(μ.restrict (cells j)), ‖K x y - K x x‖ ≤ δ)
    (hOuter : ∀ j, Integrable (fun x => ∫ y in cells j, K x y ∂μ) (μ.restrict (cells j)))
    (hDiagonal : IntegrableOn (fun x => K x x) C μ) :
    ‖(∑ j, ((μ.restrict (cells j)).real univ)⁻¹ •
                (∫ x in cells j, ∫ y in cells j, K x y ∂μ ∂μ)) - ∫ x in C, K x x ∂μ‖ ≤
      δ * μ.real C := by
  have hCell (j : J) : cells j ⊆ C := fun x hx => hCover ▸ mem_iUnion.mpr ⟨j, hx⟩
  have hCellInt (j : J) : IntegrableOn (fun x => K x x) (cells j) μ := hDiagonal.mono_set (hCell j)
  have hDiag : (∫ x in C, K x x ∂μ) = ∑ j, ∫ x in cells j, K x x ∂μ := by
    rw [← hCover]
    exact integral_iUnion_fintype hMeasurable hDisjoint hCellInt
  have hTotal : (∑ j, (μ.restrict (cells j)).real univ) = μ.real C := by
    simp only [measureReal_restrict_apply_univ]
    rw [← measureReal_iUnion_fintype hDisjoint hMeasurable, hCover]
  rw [hDiag, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j, δ * (μ.restrict (cells j)).real univ :=
      Finset.sum_le_sum fun j _ => norm_kernel_cell_diagonal_error (μ.restrict (cells j)) K
        δ (hRow j) (hOuter j) (hCellInt j)
    _ = δ * μ.real C := by rw [← Finset.mul_sum, hTotal]

theorem norm_kernel_partition_diagonal_error {J : Type*} [Fintype J]
    (μ : Measure X) [IsFiniteMeasure μ] (cells : J → Set X)
    (hMeasurable : ∀ j, MeasurableSet (cells j))
    (hDisjoint : Pairwise (Disjoint on cells)) (hCover : (⋃ j, cells j) = univ)
    (K : X → X → ℂ) (δ : ℝ)
    (hRow : ∀ j, ∀ᵐ x ∂(μ.restrict (cells j)), Integrable (K x) (μ.restrict (cells j)) ∧
      ∀ᵐ y ∂(μ.restrict (cells j)), ‖K x y - K x x‖ ≤ δ)
    (hOuter : ∀ j, Integrable (fun x => ∫ y in cells j, K x y ∂μ) (μ.restrict (cells j)))
    (hDiagonal : Integrable (fun x => K x x) μ) :
    ‖(∑ j, ((μ.restrict (cells j)).real univ)⁻¹ •
                (∫ x in cells j, ∫ y in cells j, K x y ∂μ ∂μ)) - ∫ x, K x x ∂μ‖ ≤
      δ * μ.real univ := by
  simpa only [setIntegral_univ] using norm_kernel_partition_diagonal_error_on μ cells hMeasurable
    hDisjoint hCover K δ hRow hOuter hDiagonal.integrableOn

end WP.V5.AmbientSpectral


noncomputable section
set_option autoImplicit false

open Filter Finset
open scoped _root_.Topology InnerProductSpace

namespace WP.V5.AmbientSpectral

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private theorem hasSum_adjoint_coefficients (basis : HilbertBasis ι ℂ E)
    (U : E →L[ℂ] E) (v : E) :
    HasSum (fun i => ‖inner ℂ v (U.adjoint (basis i))‖ ^ 2) (‖U v‖ ^ 2) := by
  simpa only [ContinuousLinearMap.adjoint_inner_right] using
    basis_norm_coefficient_sum basis (U v)

private theorem projection_basis_energy_le {J : Type*} [Fintype J]
    (basis : HilbertBasis ι ℂ E) (U P : E →L[ℂ] E)
    (hP : IsSelfAdjoint P) (v : J → E)
    (hPnorm : ∀ x, ‖P x‖ ^ 2 = ∑ j, ‖inner ℂ (v j) x‖ ^ 2) (s : Finset ι) :
    (∑ i ∈ s, ‖U (P (basis i))‖ ^ 2) ≤ ∑ j, ‖U (v j)‖ ^ 2 := by
  have hColumn (i : ι) :
      HasSum (fun k => ‖inner ℂ (basis i) (P (U.adjoint (basis k)))‖ ^ 2)
        (‖U (P (basis i))‖ ^ 2) := by
    simpa only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply, hP.adjoint_eq] using
      hasSum_adjoint_coefficients basis (U.comp P) (basis i)
  have hFinite := hasSum_sum (s := s) (fun i _ => hColumn i)
  have hTarget : HasSum (fun k => ‖P (U.adjoint (basis k))‖ ^ 2)
      (∑ j, ‖U (v j)‖ ^ 2) := by
    simpa only [hPnorm] using
      (hasSum_sum (s := (univ : Finset J)) (fun j _ => hasSum_adjoint_coefficients basis U (v j)))
  have hPoint (k : ι) :
      (∑ i ∈ s, ‖inner ℂ (basis i) (P (U.adjoint (basis k)))‖ ^ 2) ≤
        ‖P (U.adjoint (basis k))‖ ^ 2 :=
    basis.orthonormal.sum_inner_products_le (s := s) _
  have h := Summable.tsum_le_tsum hPoint hFinite.summable hTarget.summable
  rwa [hFinite.tsum_eq, hTarget.tsum_eq] at h

private theorem orthonormal_image_energy_le {J : Type*} [Fintype J]
    (basis : HilbertBasis ι ℂ E) (U : E →L[ℂ] E) (hU : IsSelfAdjoint U)
    (v : J → E) (hv : Orthonormal ℂ v) (hDiag : Summable (fun i => ‖U (basis i)‖ ^ 2)) :
    (∑ j, ‖U (v j)‖ ^ 2) ≤ ∑' i, ‖U (basis i)‖ ^ 2 := by
  have hFinite := hasSum_sum (s := (univ : Finset J))
    (fun j _ => hasSum_adjoint_coefficients basis U (v j))
  have hPoint (i : ι) :
      (∑ j, ‖inner ℂ (v j) (U.adjoint (basis i))‖ ^ 2) ≤ ‖U (basis i)‖ ^ 2 := by
    rw [hU.adjoint_eq]
    exact hv.sum_inner_products_le (s := univ) _
  have h := Summable.tsum_le_tsum hPoint hFinite.summable hDiag
  rwa [hFinite.tsum_eq] at h

/-- If a sequence of orthogonal finite-dimensional compressions converges in the image of the square-root operator and its nonnegative
diagonals converge to a finite value, that value is the full positive
Hilbert diagonal. No choice of Hilbert basis enters the finite trace limit. -/
theorem hasSum_positive_diagonal_of_finite_projections
    (basis : HilbertBasis ι ℂ E) (U : E →L[ℂ] E) (hU : IsSelfAdjoint U)
    (J : ℕ → Type*) [∀ n, Fintype (J n)] (v : ∀ n, J n → E)
    (hv : ∀ n, Orthonormal ℂ (v n))
    (P : ℕ → E →L[ℂ] E) (hP : ∀ n, IsSelfAdjoint (P n))
    (hPnorm : ∀ n x, ‖P n x‖ ^ 2 = ∑ j, ‖inner ℂ (v n j) x‖ ^ 2)
    (hStrong : ∀ x, Tendsto (fun n => U (P n x)) atTop (𝓝 (U x)))
    (τ : ℝ) (hTrace : Tendsto (fun n => ∑ j, ‖U (v n j)‖ ^ 2) atTop (𝓝 τ)) :
    HasSum (fun i => ‖U (basis i)‖ ^ 2) τ := by
  have hBound (s : Finset ι) : (∑ i ∈ s, ‖U (basis i)‖ ^ 2) ≤ τ := by
    have hTerm (i : ι) : Tendsto (fun n => ‖U (P n (basis i))‖ ^ 2)
        atTop (𝓝 (‖U (basis i)‖ ^ 2)) :=
      (hStrong (basis i)).norm.pow 2
    have hSum := tendsto_finsetSum s (fun i _ => hTerm i)
    exact le_of_tendsto_of_tendsto' hSum hTrace
      (fun n => projection_basis_energy_le basis U (P n) (hP n) (v n) (hPnorm n) s)
  have hPos : 0 ≤ (fun i => ‖U (basis i)‖ ^ 2) := fun _ => sq_nonneg _
  have hDiag := summable_of_sum_le hPos hBound
  have hLe := Real.tsum_le_of_sum_le hPos hBound
  have hGe : τ ≤ ∑' i, ‖U (basis i)‖ ^ 2 := le_of_tendsto' hTrace
    (fun n => orthonormal_image_energy_le basis U hU (v n) (hv n) hDiag)
  simpa only [le_antisymm hLe hGe] using hDiag.hasSum


/-- The actual finite orthogonal projection onto a finite family of
orthonormal vectors is the sum of its rank-one projections. -/
def finiteOrthonormalProjection {J : Type*} [Fintype J] (v : J → E) : E →L[ℂ] E :=
  ∑ j, InnerProductSpace.rankOne ℂ (v j) (v j)

theorem finiteOrthonormalProjection_apply {J : Type*} [Fintype J] (v : J → E) (x : E) :
    finiteOrthonormalProjection v x = ∑ j, inner ℂ (v j) x • v j := by
  simp only [finiteOrthonormalProjection, ContinuousLinearMap.sum_apply,
    InnerProductSpace.rankOne_apply]

private theorem finiteOrthonormalProjection_selfAdjoint {J : Type*} [Fintype J] (v : J → E) :
    IsSelfAdjoint (finiteOrthonormalProjection v) := by
  change star (∑ j, InnerProductSpace.rankOne ℂ (v j) (v j)) =
    ∑ j, InnerProductSpace.rankOne ℂ (v j) (v j)
  simp only [star_sum, ContinuousLinearMap.star_eq_adjoint, InnerProductSpace.adjoint_rankOne]

private theorem finiteOrthonormalProjection_sq {J : Type*} [Fintype J] (v : J → E)
    (hv : Orthonormal ℂ v) (x : E) :
    ‖finiteOrthonormalProjection v x‖ ^ 2 = ∑ j, ‖inner ℂ (v j) x‖ ^ 2 := by
  rw [finiteOrthonormalProjection_apply]
  have hInner := hv.inner_sum (fun j => inner ℂ (v j) x) (fun j => inner ℂ (v j) x) univ
  have hNorm := congrArg Complex.re hInner
  have hLeft (y : E) : (inner ℂ y y).re = ‖y‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [hLeft] at hNorm
  have hRight (z : ℂ) : ((starRingEnd ℂ) z * z).re = ‖z‖ ^ 2 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  simpa only [Complex.re_sum, hRight] using hNorm

/-- The strong limit of finite orthogonal projections can be checked on a
dense range when the limiting operator and all projections are contractions. -/
theorem finiteOrthonormalProjection_tendsto_contraction_of_denseRange {F : Type*}
    (f : F → E) (hf : DenseRange f) (Q : E →L[ℂ] E) (hQ : ∀ z, ‖Q z‖ ≤ ‖z‖)
    (J : ℕ → Type*) [∀ n, Fintype (J n)] (v : ∀ n, J n → E)
    (hv : ∀ n, Orthonormal ℂ (v n))
    (hDense : ∀ y, Tendsto (fun n => finiteOrthonormalProjection (v n) (f y))
      atTop (𝓝 (Q (f y)))) (x : E) :
    Tendsto (fun n => finiteOrthonormalProjection (v n) x) atTop (𝓝 (Q x)) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨y, hy⟩ := Metric.denseRange_iff.1 hf x (ε / 4) (by positivity)
  filter_upwards [Metric.tendsto_nhds.1 (hDense y) (ε / 2) (half_pos hε)] with n hn
  let P := finiteOrthonormalProjection (v n)
  have hContract (z : E) : ‖P z‖ ≤ ‖z‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [finiteOrthonormalProjection_sq (v n) (hv n)]
    exact (hv n).sum_inner_products_le (s := univ) z
  have hPdist : dist (P x) (P (f y)) ≤ dist x (f y) := by
    rw [dist_eq_norm, dist_eq_norm, ← P.map_sub]
    exact hContract _
  have hQdist : dist (Q (f y)) (Q x) ≤ dist x (f y) := by
    rw [dist_comm (Q (f y)) (Q x), dist_eq_norm, dist_eq_norm, ← Q.map_sub]
    exact hQ _
  change dist (P (f y)) (Q (f y)) < ε / 2 at hn
  calc
    dist (P x) (Q x) ≤ dist (P x) (P (f y)) + (dist (P (f y)) (Q (f y)) + dist (Q (f y)) (Q x)) :=
      (dist_triangle _ _ _).trans (add_le_add_right (dist_triangle _ _ _) _)
    _ < ε := by linarith

theorem finiteOrthonormalProjection_tendsto_of_denseRange {F : Type*}
    (f : F → E) (hf : DenseRange f)
    (J : ℕ → Type*) [∀ n, Fintype (J n)] (v : ∀ n, J n → E)
    (hv : ∀ n, Orthonormal ℂ (v n))
    (hDense : ∀ y, Tendsto (fun n => finiteOrthonormalProjection (v n) (f y))
      atTop (𝓝 (f y))) (x : E) :
    Tendsto (fun n => finiteOrthonormalProjection (v n) x) atTop (𝓝 x) :=
  finiteOrthonormalProjection_tendsto_contraction_of_denseRange f hf
    (ContinuousLinearMap.id ℂ E) (fun _ => le_rfl) J v hv hDense x

/-- A limit of the ordinary finite-dimensional positive traces gives the
basis diagonal of the original square of the same self-adjoint operator. -/
theorem hasSum_positive_square_trace_of_finite_projections
    (basis : HilbertBasis ι ℂ E) (U : E →L[ℂ] E) (hU : IsSelfAdjoint U)
    (J : ℕ → Type*) [∀ n, Fintype (J n)] (v : ∀ n, J n → E)
    (hv : ∀ n, Orthonormal ℂ (v n))
    (hStrong : ∀ x, Tendsto (fun n => U (finiteOrthonormalProjection (v n) x))
      atTop (𝓝 (U x)))
    (τ : ℝ) (hTrace : Tendsto (fun n => ∑ j, (inner ℂ (v n j) (U (U (v n j)))).re)
      atTop (𝓝 τ)) :
    HasSum (fun i => inner ℂ (basis i) (U (U (basis i)))) (τ : ℂ) := by
  have hSquare (x : E) : inner ℂ x (U (U x)) = ((‖U x‖ ^ 2 : ℝ) : ℂ) := by
    calc
      _ = inner ℂ x (U.adjoint (U x)) := by rw [hU.adjoint_eq]
      _ = inner ℂ (U x) (U x) := ContinuousLinearMap.adjoint_inner_right U x (U x)
      _ = _ := by rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow] <;> rfl
  have hTrace' : Tendsto (fun n => ∑ j, ‖U (v n j)‖ ^ 2) atTop (𝓝 τ) := by
    simpa only [hSquare, Complex.ofReal_re] using hTrace
  have h := hasSum_positive_diagonal_of_finite_projections basis U hU J v hv
    (fun n => finiteOrthonormalProjection (v n)) (fun n => finiteOrthonormalProjection_selfAdjoint _)
    (fun n => finiteOrthonormalProjection_sq (v n) (hv n)) hStrong τ hTrace'
  simpa only [hSquare, Complex.ofRealCLM_apply] using Complex.ofRealCLM.hasSum h

end WP.V5.AmbientSpectral


noncomputable section
set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal Function InnerProductSpace

namespace WP.V5.AmbientSpectral

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-- The unit constant vector on a positive-mass measurable cell of `L²(μ)`. -/
def normalizedCellIndicator {s : Set X} (hs : MeasurableSet s) : Lp ℂ 2 μ :=
  (((Real.sqrt (μ.real s))⁻¹ : ℝ) : ℂ) •
    indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℂ)

private theorem inv_sqrt_mul_inv_sqrt {m : ℝ} (hm : 0 ≤ m) :
    (Real.sqrt m)⁻¹ * (Real.sqrt m)⁻¹ = m⁻¹ := by
  rw [← pow_two, inv_pow, Real.sq_sqrt hm]

/-- Positive-mass disjoint cells give an orthonormal family of the original
normalized indicator functions in the underlying `L²(μ)`. -/
theorem orthonormal_normalizedCellIndicator {J : Type*} (cells : J → Set X)
    (hMeasurable : ∀ j, MeasurableSet (cells j)) (hMass : ∀ j, 0 < μ (cells j))
    (hDisjoint : Pairwise (Disjoint on cells)) :
    Orthonormal ℂ (fun j => normalizedCellIndicator μ (hMeasurable j)) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  simp only [normalizedCellIndicator, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    L2.inner_indicatorConstLp_one_indicatorConstLp_one]
  by_cases h : i = j
  · subst j
    have hm : 0 < μ.real (cells i) :=
      ENNReal.toReal_pos (hMass i).ne' (measure_ne_top μ (cells i))
    rw [if_pos rfl, inter_self, ← mul_assoc]
    simp only [← Complex.ofReal_mul, inv_sqrt_mul_inv_sqrt hm.le]
    push_cast
    exact inv_mul_cancel₀ (by exact_mod_cast hm.ne')
  · have hEmpty : cells i ∩ cells j = ∅ := disjoint_iff_inter_eq_empty.mp (hDisjoint h)
    simp [h, hEmpty]

/-- If the operator acts by the given integral kernel, its diagonal in a
normalized cell indicator is the normalized double integral on that cell. -/
theorem inner_normalizedCellIndicator_kernel (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (K : X → X → ℂ)
    (hKernel : ∀ f : Lp ℂ 2 μ,
      ∀ᵐ x ∂μ, (T f) x = ∫ y, K x y * f y ∂μ)
    {s : Set X} (hs : MeasurableSet s) :
    inner ℂ (normalizedCellIndicator μ hs) (T (normalizedCellIndicator μ hs)) =
      (μ.real s)⁻¹ • (∫ x in s, ∫ y in s, K x y ∂μ ∂μ) := by
  let w : Lp ℂ 2 μ := indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℂ)
  let r := (Real.sqrt (μ.real s))⁻¹
  have hIndicator : ⇑w =ᵐ[μ] s.indicator (fun _ => (1 : ℂ)) := indicatorConstLp_coeFn
  have hRows : ∀ᵐ x ∂μ, (T w) x = ∫ y in s, K x y ∂μ := by
    filter_upwards [hKernel w] with x hx
    refine hx.trans ?_
    rw [← integral_indicator hs]
    apply integral_congr_ae
    filter_upwards [hIndicator] with y hy
    by_cases hys : y ∈ s <;> simp [hy, hys]
  have hUnnormalized : inner ℂ w (T w) = ∫ x in s, ∫ y in s, K x y ∂μ ∂μ := by
    calc
      inner ℂ w (T w) = ∫ x in s, (T w) x ∂μ :=
        L2.inner_indicatorConstLp_one hs (measure_ne_top μ s) (T w)
      _ = _ := setIntegral_congr_ae hs (hRows.mono fun _ hx _ => hx)
  have hr : r * r = (μ.real s)⁻¹ := inv_sqrt_mul_inv_sqrt measureReal_nonneg
  change inner ℂ ((r : ℂ) • w) (T ((r : ℂ) • w)) = _
  rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
    ← Complex.ofReal_mul, hr, hUnnormalized, Complex.real_smul]

end WP.V5.AmbientSpectral


noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Function InnerProductSpace Topology

namespace WP.V5.AmbientSpectral

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

private theorem coe_normalizedCellIndicator {s : Set X} (hs : MeasurableSet s) :
    ⇑(normalizedCellIndicator μ hs) =ᵐ[μ]
      (((Real.sqrt (μ.real s))⁻¹ : ℝ) : ℂ) • s.indicator (fun _ => (1 : ℂ)) := by
  unfold normalizedCellIndicator
  refine (Lp.coeFn_smul _ _).trans ?_
  have h : ⇑(indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℂ)) =ᵐ[μ]
      s.indicator (fun _ => (1 : ℂ)) := indicatorConstLp_coeFn
  filter_upwards [h] with x hx
  simp only [Pi.smul_apply, hx]

/-- The finite orthogonal projection along normalized cell indicators
acts by the actual average on each cell. -/
theorem finiteOrthonormalProjection_cells_ae {J : Type*} [Fintype J]
    (cells : J → Set X) (hMeasurable : ∀ j, MeasurableSet (cells j))
    (f : Lp ℂ 2 μ) :
    ⇑(finiteOrthonormalProjection (fun j => normalizedCellIndicator μ (hMeasurable j)) f) =ᵐ[μ]
      fun x => ∑ j, (cells j).indicator
        (fun _ => (μ.real (cells j))⁻¹ • (∫ y in cells j, f y ∂μ)) x := by
  rw [finiteOrthonormalProjection_apply]
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  let avg (j : J) (x : X) := (cells j).indicator
    (fun _ => (μ.real (cells j))⁻¹ • (∫ y in cells j, f y ∂μ)) x
  have hSum : (∑ j, avg j) = (fun x => ∑ j, avg j x) := by
    funext x
    rw [Finset.sum_apply]
  change _ =ᵐ[μ] (fun x => ∑ j, avg j x)
  rw [← hSum]
  apply eventuallyEq_sum
  intro j hj
  let s := cells j
  let r := (Real.sqrt (μ.real s))⁻¹
  let w := normalizedCellIndicator μ (hMeasurable j)
  have hCoeff : inner ℂ w f = r • (∫ y in s, f y ∂μ) := by
    unfold w normalizedCellIndicator
    rw [inner_smul_left, Complex.conj_ofReal, Complex.real_smul, L2.inner_indicatorConstLp_one]
  have hr : r * r = (μ.real s)⁻¹ := by
    change (Real.sqrt (μ.real s))⁻¹ * (Real.sqrt (μ.real s))⁻¹ = _
    rw [← pow_two, inv_pow, Real.sq_sqrt measureReal_nonneg]
  refine (Lp.coeFn_smul _ _).trans ?_
  filter_upwards [coe_normalizedCellIndicator μ (hMeasurable j)] with x hx
  change inner ℂ w f • w x =
    s.indicator (fun _ => (μ.real s)⁻¹ • (∫ y in s, f y ∂μ)) x
  rw [hCoeff]
  change w x = (r : ℂ) • s.indicator (fun _ => (1 : ℂ)) x at hx
  rw [hx]
  by_cases h : x ∈ s
  · rw [indicator_of_mem h, indicator_of_mem h, Complex.real_smul, Complex.real_smul,
      ← hr, Complex.ofReal_mul]
    simp only [smul_eq_mul, mul_one] <;> ring
  · simp [indicator_of_notMem h]

end WP.V5.AmbientSpectral


noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Metric Set
open scoped ENNReal Function InnerProductSpace Topology

namespace WP.V5.AmbientSpectral

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsFiniteMeasure μ]

theorem norm_lp_le_uniform_ae (f : Lp ℂ 2 μ) {c : ℝ} (hc : 0 ≤ c)
    (hae : ∀ᵐ x ∂μ, ‖f x‖ ≤ c) : ‖f‖ ≤ c * Real.sqrt (μ.real univ) := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (Real.sqrt_nonneg _))).mp
  have hre (z : ℂ) : (inner ℂ z z).re = ‖z‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  have hNorm : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
    have h : (inner ℂ f f).re = ‖f‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [← h, L2.inner_def]
    change Complex.reCLM (∫ x, inner ℂ (f x) (f x) ∂μ) = _
    rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner f f)]
    exact integral_congr_ae (ae_of_all _ fun x => hre (f x))
  have hF : Integrable (fun x => ‖f x‖ ^ 2) μ := (Lp.memLp f).norm.integrable_sq
  calc
    _ = ∫ x, ‖f x‖ ^ 2 ∂μ := hNorm
    _ ≤ ∫ _ : X, c ^ 2 ∂μ := integral_mono_ae hF (integrable_const _) <|
      hae.mono fun _ hx => pow_le_pow_left₀ (norm_nonneg _) hx 2
    _ = (c * Real.sqrt (μ.real univ)) ^ 2 := by
      rw [integral_const, smul_eq_mul, mul_pow, Real.sq_sqrt measureReal_nonneg, mul_comm]

theorem normalized_cell_mean_error
    (f : X → ℂ) {s : Set X} {x : X} {c : ℝ}
    (hInt : Integrable f (μ.restrict s)) (hm : 0 < (μ.restrict s).real univ)
    (h : ∀ᵐ y ∂(μ.restrict s), ‖f y - f x‖ ≤ c) :
    ‖((μ.restrict s).real univ)⁻¹ • (∫ y in s, f y ∂μ) - f x‖ ≤ c := by
  let ν := μ.restrict s
  let m := ν.real univ
  have hI := norm_integral_le_of_norm_le_const h
  have hId : m⁻¹ • (∫ y, f y ∂ν) - f x = m⁻¹ • (∫ y, f y - f x ∂ν) := by
    rw [integral_sub hInt (integrable_const _), integral_const, smul_sub, smul_smul]
    rw [inv_mul_cancel₀ hm.ne', one_smul]
  change ‖m⁻¹ • (∫ y, f y ∂ν) - f x‖ ≤ c
  rw [hId, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hm)]
  calc
    _ ≤ m⁻¹ * (c * m) := mul_le_mul_of_nonneg_left hI (inv_nonneg.mpr hm.le)
    _ = c := by
      have hm₀ : m ≠ 0 := hm.ne'
      field_simp [hm₀]

end WP.V5.AmbientSpectral


noncomputable section
set_option autoImplicit false
universe u v w

open MeasureTheory Set
open scoped ENNReal InnerProductSpace
open WP.External WP.External.HyperbolicPacking WP.V5.Local.Joint WP.V5.Local.WPSource

namespace WP.V5.AmbientSpectral

/-- The positive square root of a compression annihilates the same
complement as the projection defining the compression. -/
theorem selfAdjoint_square_root_comp_cutoff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (χ T U : E →L[ℂ] E)
    (hχ : χ.comp χ = χ) (hU : IsSelfAdjoint U)
    (hSquare : U.comp U = χ.comp (T.comp χ)) : U.comp χ = U := by
  apply ContinuousLinearMap.ext
  intro x
  let z := χ x - x
  have hχz : χ z = 0 := by
    change χ (χ x - x) = 0
    rw [map_sub, ← ContinuousLinearMap.comp_apply, hχ, sub_self]
  have hU2z : U (U z) = 0 := by
    rw [← ContinuousLinearMap.comp_apply, hSquare, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, hχz, map_zero, map_zero]
  have hUz : U z = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [← ContinuousLinearMap.adjoint_inner_right, hU.adjoint_eq, hU2z, inner_zero_right]
  change U (χ x) = U x
  exact sub_eq_zero.mp ((U.map_sub _ _).symm.trans hUz)

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  {hc : CompleteAmbient A} (B : SourceBundle A hc) (W : ClassicalWPSource B)
  (g n : ℕ) (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0))

/-- The original physical cutoff is an idempotent on the literal quotient
L² space. Its definition and truncation height remain the same. -/
theorem actualTruncationCutoff_idempotent (Y : ℝ) (hY : 1 ≤ Y) :
    let χ := actualTruncationCutoff A B W g n hs X Y hY
    χ.comp χ = χ := by
  intro χ
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  have hf := actualTruncationCutoff_coe A B W g n hs X Y hY f
  have hχf := actualTruncationCutoff_coe A B W g n hs X Y hY (χ f)
  filter_upwards [hf, hχf] with x h₁ h₂
  change (χ (χ f)) x = (χ f) x
  rw [h₂]
  by_cases hx : x ∈ WP.V5.AmbientSpectral.truncation A B W g n hs X Y
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx, h₁, indicator_of_notMem hx]

end WP.V5.AmbientSpectral


noncomputable section
set_option autoImplicit false

open Filter MeasureTheory
open scoped _root_.Topology BigOperators InnerProductSpace CStarAlgebra

namespace WP.V5.AmbientSpectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The actual compression has a positive square root, using the same
orthogonal cutoff and the already proved positive original multiplier. -/
theorem cutoff_has_selfAdjoint_square_root (χ T : E →L[ℂ] E)
    (hχ : IsSelfAdjoint χ) (hT : 0 ≤ T) :
    ∃ U : E →L[ℂ] E, IsSelfAdjoint U ∧ U.comp U = χ.comp (T.comp χ) := by
  let Z := χ.comp (T.comp χ)
  have hZ : 0 ≤ Z := by
    have h := (ContinuousLinearMap.nonneg_iff_isPositive.mp hT).conj_adjoint χ
    rw [hχ.adjoint_eq] at h
    exact ContinuousLinearMap.nonneg_iff_isPositive.mpr h
  let U := CFC.sqrt Z
  have hU : 0 ≤ U := CFC.sqrt_nonneg Z
  refine ⟨U, (ContinuousLinearMap.nonneg_iff_isPositive.mp hU).isSelfAdjoint, ?_⟩
  exact CFC.sqrt_mul_sqrt_self Z hZ

/-- Finite orthogonal cell projections need only approximate the cutoff.
The positive square root annihilates its complement, so the limiting
finite trace equals the Hilbert diagonal on the entire original space. -/
theorem positive_cutoff_hasSum_from_finite_traces {ι : Type*} (basis : HilbertBasis ι ℂ E)
    (χ T : E →L[ℂ] E) (hχ : IsSelfAdjoint χ) (hIdem : χ.comp χ = χ) (hT : 0 ≤ T)
    (J : ℕ → Type*) [∀ n, Fintype (J n)] (v : (n : ℕ) → J n → E)
    (hOrtho : ∀ n, Orthonormal ℂ (v n))
    (hProj : ∀ x : E, Tendsto (fun n => finiteOrthonormalProjection (v n) x) atTop (𝓝 (χ x)))
    (d : ℂ)
    (hTrace : Tendsto (fun n => ∑ j, inner ℂ (v n j) (χ (T (χ (v n j))))) atTop (𝓝 d)) :
    HasSum (fun i => inner ℂ (basis i) (χ (T (χ (basis i))))) d := by
  obtain ⟨U, hU, hSquare⟩ := cutoff_has_selfAdjoint_square_root χ T hχ hT
  have hCut := selfAdjoint_square_root_comp_cutoff χ T U hIdem hU hSquare
  have hForm (x : E) : inner ℂ x (χ (T (χ x))) = ((‖U x‖ ^ 2 : ℝ) : ℂ) := by
    have hu : U (U x) = χ (T (χ x)) := congrFun (congrArg DFunLike.coe hSquare) x
    rw [← hu]
    calc
      _ = inner ℂ x (U.adjoint (U x)) := by rw [hU.adjoint_eq]
      _ = inner ℂ (U x) (U x) := ContinuousLinearMap.adjoint_inner_right U x (U x)
      _ = _ := by rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow] <;> rfl
  have hWeighted (x : E) : Tendsto (fun n => U (finiteOrthonormalProjection (v n) x))
      atTop (𝓝 (U x)) := by
    have h := U.continuous.continuousAt.tendsto.comp (hProj x)
    have he : U (χ x) = U x := congrFun (congrArg DFunLike.coe hCut) x
    change Tendsto (fun n => U (finiteOrthonormalProjection (v n) x)) atTop (𝓝 (U (χ x))) at h
    rwa [he] at h
  have hIm : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 d.im) := by
    have h := (Complex.continuous_im.tendsto d).comp hTrace
    change Tendsto (fun n => (∑ j, inner ℂ (v n j) (χ (T (χ (v n j))))).im) atTop (𝓝 d.im) at h
    simpa only [Complex.im_sum, hForm, Complex.ofReal_im, Finset.sum_const_zero] using h
  have hDIm : d.im = 0 := tendsto_nhds_unique hIm tendsto_const_nhds
  have hRealD : ((d.re : ℝ) : ℂ) = d := by
    apply Complex.ext
    · exact Complex.ofReal_re _
    · simpa only [Complex.ofReal_im] using hDIm.symm
  have hRe := (Complex.continuous_re.tendsto d).comp hTrace
  have hUTrace : Tendsto (fun n => ∑ j, (inner ℂ (v n j) (U (U (v n j)))).re)
      atTop (𝓝 d.re) := by
    change Tendsto (fun n => (∑ j, inner ℂ (v n j) (χ (T (χ (v n j))))).re) atTop (𝓝 d.re) at hRe
    simpa only [Complex.re_sum, ← ContinuousLinearMap.comp_apply, hSquare] using hRe
  have hFull := hasSum_positive_square_trace_of_finite_projections basis U hU J v hOrtho
    hWeighted d.re hUTrace
  simpa only [← ContinuousLinearMap.comp_apply, hSquare, hRealD] using hFull

end WP.V5.AmbientSpectral


noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Metric Set
open scoped BigOperators ENNReal Function InnerProductSpace Topology

namespace WP.V5.AmbientSpectral

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Partition a measurable truncation contained in an actual compact set.
The cells cover the truncation itself, including its original boundary choice. -/
theorem exists_truncation_small_cells {C K : Set X} (hC : MeasurableSet C) (hK : IsCompact K)
    (hCK : C ⊆ K) {d : ℝ} (hd : 0 < d) :
    ∃ n : ℕ, ∃ cells : Fin n → Set X,
      (∀ j, MeasurableSet (cells j)) ∧ Pairwise (Disjoint on cells) ∧
      (⋃ j, cells j) = C ∧ (∀ j x y, x ∈ cells j → y ∈ cells j → dist x y < d) := by
  classical
  obtain ⟨centres, _, hFinite, hCover⟩ := hK.finite_cover_balls (half_pos hd)
  letI : Fintype centres := hFinite.fintype
  let e := (Fintype.equivFin centres).symm
  let B := fun j : Fin (Fintype.card centres) => C ∩ ball ((e j).val : X) (d / 2)
  have hB : (⋃ j, B j) = C := by
    ext x
    constructor
    · intro hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      exact hj.1
    · intro hx
      obtain ⟨y, hy⟩ := mem_iUnion.mp (hCover (hCK hx))
      obtain ⟨hyC, hxy⟩ := mem_iUnion.mp hy
      refine mem_iUnion.mpr ⟨e.symm ⟨y, hyC⟩, hx, ?_⟩
      simpa only [Equiv.apply_symm_apply] using hxy
  have hMeas (j : Fin (Fintype.card centres)) : MeasurableSet (B j) :=
    hC.inter isOpen_ball.measurableSet
  refine ⟨Fintype.card centres, disjointed B, ?_, disjoint_disjointed _, iUnion_disjointed.trans hB, ?_⟩
  · intro j
    rw [disjointed_eq_inter_compl]
    exact (hMeas j).inter (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => (hMeas k).compl)
  · intro j x y hx hy
    have hX : dist x (e j).val < d / 2 := (disjointed_subset B j hx).2
    have hY : dist (e j).val y < d / 2 := by
      rw [dist_comm]
      exact (disjointed_subset B j hy).2
    exact (dist_triangle x (e j).val y).trans_lt (by linarith)

variable (μ : Measure X) [IsFiniteMeasure μ] [μ.WeaklyRegular]

/-- The literal finite cell operators on the whole original L² space
converge strongly to its given truncation projection. -/
theorem tendsto_truncation_cell_projections
    {C K : Set X} (hK : IsCompact K) (hCK : C ⊆ K)
    (χ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (hContract : ∀ f, ‖χ f‖ ≤ ‖f‖)
    (hχ : ∀ f, ⇑(χ f) =ᵐ[μ] C.indicator f)
    (J : ℕ → Type*) [∀ n, Fintype (J n)] (cells : ∀ n, J n → Set X)
    (hM : ∀ n j, MeasurableSet (cells n j)) (hDisj : ∀ n, Pairwise (Disjoint on cells n))
    (hCover : ∀ n, (⋃ j, cells n j) = C)
    (hDiam : ∀ d : ℝ, 0 < d → ∀ᶠ n in atTop,
      ∀ j x y, x ∈ cells n j → y ∈ cells n j → dist x y < d) (f : Lp ℂ 2 μ) :
    let Positive n := {j : J n // 0 < μ (cells n j)}
    let v (n : ℕ) (j : Positive n) := normalizedCellIndicator μ (hM n j)
    Tendsto (fun n => finiteOrthonormalProjection (v n) f) atTop (𝓝 (χ f)) := by
  classical
  intro Positive v
  let e := BoundedContinuousFunction.toLp (E := ℂ) 2 μ ℂ
  have hDense : DenseRange (e : BoundedContinuousFunction X ℂ → Lp ℂ 2 μ) :=
    BoundedContinuousFunction.toLp_denseRange (p := 2) ℂ μ ℂ (by norm_num)
  have hOrtho (n : ℕ) : Orthonormal ℂ (v n) :=
    orthonormal_normalizedCellIndicator μ (fun j : Positive n => cells n j)
      (fun j => hM n j) (fun j => j.property)
      (fun i j h => hDisj n (fun heq => h (Subtype.ext heq)))
  refine finiteOrthonormalProjection_tendsto_contraction_of_denseRange
    (e : BoundedContinuousFunction X ℂ → Lp ℂ 2 μ)
    hDense χ hContract Positive v hOrtho ?_ f
  intro g
  apply Metric.tendsto_nhds.2
  intro ε hε
  let k := Real.sqrt (μ.real univ)
  let c := ε / (k + 1)
  have hk : 0 ≤ k := Real.sqrt_nonneg _
  have hc : 0 < c := div_pos hε (by linarith)
  have hErrSmall : c * k < ε := by
    calc
      c * k = ε * (k / (k + 1)) := by dsimp [c]; ring
      _ < ε * 1 := by
        apply mul_lt_mul_of_pos_left _ hε
        apply (div_lt_iff₀ (show 0 < k + 1 by linarith)).2
        linarith
      _ = ε := mul_one ε
  have hUC := hK.uniformContinuousOn_of_continuous g.continuous.continuousOn
  obtain ⟨d, hd, hMod⟩ := Metric.uniformContinuousOn_iff.1 hUC c hc
  filter_upwards [hDiam d hd] with n hn
  let P := finiteOrthonormalProjection (v n)
  let u := e g
  have hCellC (j : J n) : cells n j ⊆ C := fun x hx => hCover n ▸ mem_iUnion.mpr ⟨j, hx⟩
  have hAgreement : ⇑u =ᵐ[μ] g := BoundedContinuousFunction.coeFn_toLp 2 μ ℂ g
  have hProjection := finiteOrthonormalProjection_cells_ae μ
    (fun j : Positive n => cells n j) (fun j => hM n j) u
  have hCellMass : ∀ᵐ x ∂μ, ∀ j : J n, x ∈ cells n j → 0 < μ (cells n j) := by
    apply ae_all_iff.mpr
    intro j
    by_cases h : 0 < μ (cells n j)
    · exact ae_of_all _ fun _ _ => h
    · have hz : μ (cells n j) = 0 := le_antisymm (not_lt.mp h) zero_le
      have hOutside : ∀ᵐ x ∂μ, x ∉ cells n j := by
        rw [ae_iff]
        simp only [not_not]
        change μ (cells n j) = 0
        exact hz
      filter_upwards [hOutside] with x hx hy
      exact (hx hy).elim
  have hErr : ∀ᵐ x ∂μ, ‖(P u - χ u) x‖ ≤ c := by
    filter_upwards [hProjection, hAgreement, hCellMass, Lp.coeFn_sub (P u) (χ u), hχ u]
      with x hP hu hMass hSub hCut
    rw [hSub]
    change ‖(P u) x - (χ u) x‖ ≤ c
    change (P u) x = _ at hP
    rw [hP, hCut]
    by_cases hx : x ∈ C
    · obtain ⟨j, hj⟩ := mem_iUnion.mp ((hCover n).symm ▸ hx)
      let i : Positive n := ⟨j, hMass j hj⟩
      have hPos : 0 < (μ.restrict (cells n i)).real univ := by
        rw [measureReal_restrict_apply_univ]
        exact ENNReal.toReal_pos i.property.ne' (measure_ne_top _ _)
      have hOff (k : Positive n) (hk : k ≠ i) : x ∉ cells n k := by
        intro hx
        exact Set.disjoint_left.mp (hDisj n (fun he => hk (Subtype.ext he))) hx hj
      have hRaw :
          (∑ k : Positive n, (cells n k).indicator
            (fun _ => (μ.real (cells n k))⁻¹ • (∫ y in cells n k, u y ∂μ)) x) =
            (μ.real (cells n i))⁻¹ • (∫ y in cells n i, u y ∂μ) := by
        rw [Finset.sum_eq_single i]
        · exact indicator_of_mem hj _
        · intro k _ hk
          exact indicator_of_notMem (hOff k hk) _
        · simp
      have hInt : (∫ y in cells n i, u y ∂μ) = ∫ y in cells n i, g y ∂μ :=
        setIntegral_congr_ae (hM n i) (hAgreement.mono fun _ h _ => h)
      rw [hRaw, hInt, indicator_of_mem hx, hu, ← measureReal_restrict_apply_univ]
      have hgInt : Integrable g (μ.restrict (cells n i)) := Integrable.of_bound
        g.continuous.measurable.aestronglyMeasurable ‖g‖ (ae_of_all _ fun x => g.norm_coe_le_norm x)
      apply normalized_cell_mean_error μ g hgInt hPos
      filter_upwards [ae_restrict_mem (hM n i)] with y hy
      rw [← dist_eq_norm]
      exact (hMod y (hCK (hCellC i hy)) x (hCK hx) (hn i y x hy hj)).le
    · have hOutside (j : Positive n) : x ∉ cells n j := fun hxj => hx (hCellC j hxj)
      simp only [indicator_of_notMem hx, indicator_of_notMem (hOutside _),
        Finset.sum_const_zero, sub_zero, norm_zero]
      exact hc.le
  rw [dist_eq_norm]
  exact (norm_lp_le_uniform_ae μ (P u - χ u) hc.le hErr).trans_lt hErrSmall

end WP.V5.AmbientSpectral


noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Metric Set
open scoped BigOperators ENNReal Function InnerProductSpace Topology

namespace WP.V5.AmbientSpectral

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsFiniteMeasure μ]

/-- Finite double-cell diagonals converge to the exact integral on the
original measurable truncation. Continuity is needed only on its compact
containing set, so values away from the cutoff never enter. -/
theorem tendsto_truncation_kernel_diagonal [SecondCountableTopology X]
    {C D : Set X} (hD : IsCompact D) (hCD : C ⊆ D)
    (K : X → X → ℂ) (hK : ContinuousOn (Function.uncurry K) (D ×ˢ D))
    (J : ℕ → Type*) [∀ n, Fintype (J n)] (cells : ∀ n, J n → Set X)
    (hMeasurable : ∀ n j, MeasurableSet (cells n j))
    (hDisjoint : ∀ n, Pairwise (Disjoint on cells n)) (hCover : ∀ n, (⋃ j, cells n j) = C)
    (hDiam : ∀ d : ℝ, 0 < d → ∀ᶠ n in atTop,
      ∀ j x y, x ∈ cells n j → y ∈ cells n j → dist x y < d) :
    Tendsto (fun n => ∑ j, ((μ.restrict (cells n j)).real univ)⁻¹ •
      (∫ x in cells n j, ∫ y in cells n j, K x y ∂μ ∂μ))
      atTop (𝓝 (∫ x in C, K x x ∂μ)) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  let m := μ.real C
  let δ := ε / (m + 1)
  have hm : 0 ≤ m := measureReal_nonneg
  have hδ : 0 < δ := div_pos hε (by linarith)
  have hSmall : δ * m < ε := by
    calc
      δ * m = ε * (m / (m + 1)) := by dsimp [δ]; ring
      _ < ε * 1 := by
        apply mul_lt_mul_of_pos_left _ hε
        apply (div_lt_iff₀ (show 0 < m + 1 by linarith)).2
        linarith
      _ = ε := mul_one ε
  obtain ⟨d, hd, hMod⟩ := Metric.uniformContinuousOn_iff.1
    ((hD.prod hD).uniformContinuousOn_of_continuous hK) δ hδ
  filter_upwards [hDiam d hd] with n hn
  have hCell (j : J n) : cells n j ⊆ D := fun x hx => hCD (hCover n ▸ mem_iUnion.mpr ⟨j, hx⟩)
  have hOverall : IntegrableOn (Function.uncurry K) (D ×ˢ D) (μ.prod μ) :=
    hK.integrableOn_compact (hD.prod hD)
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ hSmall
  apply norm_kernel_partition_diagonal_error_on μ (cells n) (hMeasurable n) (hDisjoint n) (hCover n)
  · intro j
    filter_upwards [ae_restrict_mem (hMeasurable n j)] with x hx
    have hxD := hCell j hx
    refine ⟨((hK.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun y hy => show (x, y) ∈ D ×ˢ D from ⟨hxD, hy⟩)).integrableOn_compact hD).mono_set
      (hCell j), ?_⟩
    filter_upwards [ae_restrict_mem (hMeasurable n j)] with y hy
    rw [← dist_eq_norm]
    exact (hMod (x, y) ⟨hxD, hCell j hy⟩ (x, x) ⟨hxD, hxD⟩
      (by rw [Prod.dist_eq, dist_self, max_lt_iff]; exact ⟨hd, hn j y x hy hx⟩)).le
  · intro j
    have hInt : Integrable (Function.uncurry K)
        ((μ.restrict (cells n j)).prod (μ.restrict (cells n j))) := by
      rw [Measure.prod_restrict]
      exact hOverall.mono_set (Set.prod_mono (hCell j) (hCell j))
    exact hInt.integral_prod_left
  · have hDiag : ContinuousOn (fun x => K x x) D :=
      hK.comp (continuous_id.prodMk continuous_id).continuousOn (fun x hx => ⟨hx, hx⟩)
    exact (hDiag.integrableOn_compact hD).mono_set hCD

/-- Norm bound for the given original indicator cutoff, obtained from its
actual almost-everywhere representative. -/
theorem norm_cutoff_of_indicator {C : Set X} (hC : MeasurableSet C)
    (χ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (hχ : ∀ f, ⇑(χ f) =ᵐ[μ] C.indicator f)
    (f : Lp ℂ 2 μ) : ‖χ f‖ ≤ ‖f‖ := by
  have h := (Lp.memLp f).indicator hC
  have he : χ f = h.toLp (C.indicator f) := Lp.ext ((hχ f).trans h.coeFn_toLp.symm)
  rw [he, Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_indicator_le f hC)

end WP.V5.AmbientSpectral


noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped BigOperators ENNReal Topology InnerProductSpace

namespace WP.V5.AmbientSpectral

variable {X : Type*} [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsFiniteMeasure μ] [μ.WeaklyRegular]

/-- A continuous, localised kernel gives the entire original Hilbert trace
of the positive compression once the normalized indicator matrix elements
are matched on those same cells. -/
theorem truncation_kernel_hasSum_hilbert_diagonal
    {C D : Set X} (hC : MeasurableSet C) (hD : IsCompact D) (hCD : C ⊆ D)
    {ι : Type*} (basis : HilbertBasis ι ℂ (Lp ℂ 2 μ))
    (χ T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (hχ : IsSelfAdjoint χ) (hIdem : χ.comp χ = χ)
    (hχRep : ∀ f, ⇑(χ f) =ᵐ[μ] C.indicator f) (hT : 0 ≤ T)
    (K : X → X → ℂ) (hK : ContinuousOn (Function.uncurry K) (D ×ˢ D))
    (hCell : ∀ (s : Set X) (hs : MeasurableSet s), s ⊆ C → 0 < μ s →
      let u := normalizedCellIndicator μ hs
      inner ℂ u (χ (T (χ u))) = (μ.real s)⁻¹ • (∫ x in s, ∫ y in s, K x y ∂μ ∂μ)) :
    HasSum (fun i => inner ℂ (basis i) (χ (T (χ (basis i))))) (∫ x in C, K x x ∂μ) := by
  classical
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  choose N cells hMeas hDisj hCover hFine using
    (fun n => exists_truncation_small_cells hC hD hCD (hε n))
  let J (n : ℕ) := Fin (N n)
  let Positive (n : ℕ) := {j : J n // 0 < μ (cells n j)}
  let v (n : ℕ) (j : Positive n) := normalizedCellIndicator μ (hMeas n j)
  have hOrtho (n : ℕ) : Orthonormal ℂ (v n) :=
    orthonormal_normalizedCellIndicator μ (fun j : Positive n => cells n j)
      (fun j => hMeas n j) (fun j => j.property)
      (fun i j hij => hDisj n (fun he => hij (Subtype.ext he)))
  have hSmall : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hDiam (d : ℝ) (hd : 0 < d) : ∀ᶠ n in atTop,
      ∀ j x y, x ∈ cells n j → y ∈ cells n j → dist x y < d := by
    filter_upwards [Metric.tendsto_nhds.1 hSmall d hd] with n hNear j x y hx hy
    have hLt : ε n < d := by
      simpa only [Real.dist_eq, sub_zero, abs_of_pos (hε n)] using hNear
    exact (hFine n j x y hx hy).trans hLt
  have hProjection (f : Lp ℂ 2 μ) : Tendsto (fun n => finiteOrthonormalProjection (v n) f)
      atTop (𝓝 (χ f)) :=
    tendsto_truncation_cell_projections μ hD hCD χ (norm_cutoff_of_indicator μ hC χ hχRep)
      hχRep J cells hMeas hDisj hCover hDiam f
  have hWhole := tendsto_truncation_kernel_diagonal μ hD hCD K hK J cells hMeas hDisj hCover hDiam
  let term (n : ℕ) (j : J n) := (μ.real (cells n j))⁻¹ •
    (∫ x in cells n j, ∫ y in cells n j, K x y ∂μ ∂μ)
  have hSum (n : ℕ) : (∑ j : Positive n, inner ℂ (v n j) (χ (T (χ (v n j))))) = ∑ j, term n j := by
    calc
      _ = ∑ j : Positive n, term n j := Finset.sum_congr rfl (fun j _ => by
        apply hCell (cells n j) (hMeas n j) _ j.property
        exact fun x hx => hCover n ▸ mem_iUnion.mpr ⟨j.val, hx⟩)
      _ = ∑ j ∈ (Finset.univ : Finset (J n)).filter (fun j => 0 < μ (cells n j)), term n j := by
        simpa only [Finset.subtype_univ] using
          (Finset.sum_subtype_eq_sum_filter (s := (Finset.univ : Finset (J n))) (term n)
            (p := fun j => 0 < μ (cells n j)))
      _ = _ := Finset.sum_subset (Finset.filter_subset _ _) (by
        intro j _ hNot
        have hZero : μ (cells n j) = 0 :=
          le_antisymm (not_lt.mp (fun h => hNot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩))) zero_le
        simp [term, measureReal_def, hZero])
  apply positive_cutoff_hasSum_from_finite_traces basis χ T hχ hIdem hT Positive v hOrtho hProjection
  simpa only [hSum, term, measureReal_restrict_apply_univ] using hWhole

/-- The literal full-area kernel for an operator compressed to `C`; both
variables belong to the same original truncation. -/
def twoSidedTruncationKernel (C : Set X) (K : X → X → ℂ) (x y : X) : ℂ :=
  C.indicator (fun p => C.indicator (K p) y) x

/-- A row formula for the original truncated kernel yields the ambient
Hilbert diagonal, without changing the original area space or Hilbert basis. -/
theorem truncation_kernel_hasSum_of_rows {C D : Set X} (hC : MeasurableSet C)
    (hD : IsCompact D) (hCD : C ⊆ D)
    {ι : Type*} (basis : HilbertBasis ι ℂ (Lp ℂ 2 μ))
    (χ T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (hχ : IsSelfAdjoint χ) (hIdem : χ.comp χ = χ)
    (hχRep : ∀ f, ⇑(χ f) =ᵐ[μ] C.indicator f) (hT : 0 ≤ T)
    (K : X → X → ℂ) (hK : ContinuousOn (Function.uncurry K) (D ×ˢ D))
    (hAct : ∀ f : Lp ℂ 2 μ, ∀ᵐ x ∂μ,
      χ (T (χ f)) x = ∫ y, twoSidedTruncationKernel C K x y * f y ∂μ) :
    HasSum (fun i => inner ℂ (basis i) (χ (T (χ (basis i))))) (∫ x in C, K x x ∂μ) := by
  apply truncation_kernel_hasSum_hilbert_diagonal μ hC hD hCD basis χ T hχ hIdem hχRep hT K hK
  intro s hs hSub _
  let A := χ.comp (T.comp χ)
  have hEq : (∫ x in s, ∫ y in s, twoSidedTruncationKernel C K x y ∂μ ∂μ) =
      ∫ x in s, ∫ y in s, K x y ∂μ ∂μ := by
    apply setIntegral_congr_fun hs
    intro x hx
    apply setIntegral_congr_fun hs
    intro y hy
    simp only [twoSidedTruncationKernel, indicator_of_mem (hSub hx), indicator_of_mem (hSub hy)]
  intro u
  change inner ℂ u (A u) = _
  rw [inner_normalizedCellIndicator_kernel μ A (twoSidedTruncationKernel C K) hAct hs, hEq]

end WP.V5.AmbientSpectral

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set InnerProductSpace ContinuousLinearMap
open scoped BigOperators ENNReal Topology InnerProductSpace

namespace WP.V5.AmbientSpectral

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A signed trace-class sandwich is recovered by finite orthogonal cell
projections converging to the original truncation, since its rank-one
vectors already belong to the range of that truncation. -/
theorem tendsto_finite_projection_rankOne_trace (a b : I → E) (T χ : E →L[ℂ] E)
    (hN : Summable (fun i => ‖rankOne ℂ (a i) (b i)‖))
    (hT : HasSum (fun i => rankOne ℂ (a i) (b i)) T)
    (J : ℕ → Type*) [∀ n, Fintype (J n)] (v : ∀ n, J n → E)
    (hOrtho : ∀ n, Orthonormal ℂ (v n))
    (hProj : ∀ x : E, Tendsto (fun n => finiteOrthonormalProjection (v n) x) atTop (𝓝 (χ x)))
    (hFix : ∀ i, χ (a i) = a i) :
    Tendsto (fun n => ∑ j, inner ℂ (v n j) (T (v n j))) atTop
      (𝓝 (∑' i, inner ℂ (b i) (a i))) := by
  let P (n : ℕ) := finiteOrthonormalProjection (v n)
  let term (n : ℕ) (i : I) := inner ℂ (b i) (P n (a i))
  have hContract (n : ℕ) (x : E) : ‖P n x‖ ≤ ‖x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [show P n = finiteOrthonormalProjection (v n) by rfl,
      finiteOrthonormalProjection_sq (v n) (hOrtho n)]
    exact (hOrtho n).sum_inner_products_le (s := Finset.univ) x
  have hN' : Summable (fun i => ‖a i‖ * ‖b i‖) := by simpa only [norm_rankOne] using hN
  have hDom (n : ℕ) (i : I) : ‖term n i‖ ≤ ‖a i‖ * ‖b i‖ := by
    calc
      _ ≤ ‖b i‖ * ‖P n (a i)‖ := norm_inner_le_norm _ _
      _ ≤ ‖b i‖ * ‖a i‖ := mul_le_mul_of_nonneg_left (hContract n (a i)) (norm_nonneg _)
      _ = _ := mul_comm ..
  have hTerms (i : I) : Tendsto (term · i) atTop (𝓝 (inner ℂ (b i) (a i))) := by
    have h := (innerSL ℂ (b i)).continuous.tendsto (χ (a i))
    have h' := h.comp (hProj (a i))
    change Tendsto (term · i) atTop (𝓝 (inner ℂ (b i) (χ (a i)))) at h'
    rwa [hFix] at h'
  have hRow (n : ℕ) (j : J n) :
      HasSum (fun i => inner ℂ (b i) (v n j) * inner ℂ (v n j) (a i))
        (inner ℂ (v n j) (T (v n j))) := by
    have h := (innerSL ℂ (v n j)).hasSum (((ContinuousLinearMap.apply ℂ E) (v n j)).hasSum hT)
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      innerSL_apply_apply, rankOne_apply, inner_smul_right] using h
  have hFin (n : ℕ) (i : I) :
      (∑ j, inner ℂ (b i) (v n j) * inner ℂ (v n j) (a i)) = term n i := by
    change _ = inner ℂ (b i) (finiteOrthonormalProjection (v n) (a i))
    rw [finiteOrthonormalProjection_apply, inner_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [inner_smul_right, mul_comm]
  have hTrace (n : ℕ) :
      HasSum (term n) (∑ j, inner ℂ (v n j) (T (v n j))) := by
    simpa only [hFin] using (hasSum_sum (s := (Finset.univ : Finset (J n))) (fun j _ => hRow n j))
  have hLimit := tendsto_tsum_of_dominated_convergence hN' hTerms
    (Filter.Eventually.of_forall hDom)
  simpa only [(hTrace _).tsum_eq] using hLimit

end WP.V5.AmbientSpectral


noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set InnerProductSpace ContinuousLinearMap
open scoped BigOperators ENNReal Topology InnerProductSpace

namespace WP.V5.AmbientSpectral

variable {X : Type*} [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsFiniteMeasure μ] [μ.WeaklyRegular]

theorem truncation_kernel_hasSum_rankOne_diagonal
    {C D : Set X} (hC : MeasurableSet C) (hD : IsCompact D) (hCD : C ⊆ D)
    {ι I : Type*} (basis : HilbertBasis ι ℂ (Lp ℂ 2 μ))
    (χ T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (hχRep : ∀ f, ⇑(χ f) =ᵐ[μ] C.indicator f)
    (a b : I → Lp ℂ 2 μ)
    (hN : Summable (fun i => ‖rankOne ℂ (a i) (b i)‖))
    (hT : HasSum (fun i => rankOne ℂ (a i) (b i)) (χ.comp (T.comp χ)))
    (hFix : ∀ i, χ (a i) = a i)
    (K : X → X → ℂ) (hK : ContinuousOn (Function.uncurry K) (D ×ˢ D))
    (hCell : ∀ (s : Set X) (hs : MeasurableSet s), s ⊆ C → 0 < μ s →
      let u := normalizedCellIndicator μ hs
      inner ℂ u (χ (T (χ u))) = (μ.real s)⁻¹ • (∫ x in s, ∫ y in s, K x y ∂μ ∂μ)) :
    HasSum (fun i => inner ℂ (basis i) (χ (T (χ (basis i))))) (∫ x in C, K x x ∂μ) := by
  classical
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  choose N cells hMeas hDisj hCover hFine using
    (fun n => exists_truncation_small_cells hC hD hCD (hε n))
  let J (n : ℕ) := Fin (N n)
  let Positive (n : ℕ) := {j : J n // 0 < μ (cells n j)}
  let v (n : ℕ) (j : Positive n) := normalizedCellIndicator μ (hMeas n j)
  have hOrtho (n : ℕ) : Orthonormal ℂ (v n) :=
    orthonormal_normalizedCellIndicator μ (fun j : Positive n => cells n j)
      (fun j => hMeas n j) (fun j => j.property)
      (fun i j hij => hDisj n (fun he => hij (Subtype.ext he)))
  have hSmall : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hDiam (d : ℝ) (hd : 0 < d) : ∀ᶠ n in atTop,
      ∀ j x y, x ∈ cells n j → y ∈ cells n j → dist x y < d := by
    filter_upwards [Metric.tendsto_nhds.1 hSmall d hd] with n hNear j x y hx hy
    have hLt : ε n < d := by
      simpa only [Real.dist_eq, sub_zero, abs_of_pos (hε n)] using hNear
    exact (hFine n j x y hx hy).trans hLt
  have hProjection (f : Lp ℂ 2 μ) : Tendsto (fun n => finiteOrthonormalProjection (v n) f)
      atTop (𝓝 (χ f)) :=
    tendsto_truncation_cell_projections μ hD hCD χ (norm_cutoff_of_indicator μ hC χ hχRep)
      hχRep J cells hMeas hDisj hCover hDiam f
  have hWhole := tendsto_truncation_kernel_diagonal μ hD hCD K hK J cells hMeas hDisj hCover hDiam
  let term (n : ℕ) (j : J n) := (μ.real (cells n j))⁻¹ •
    (∫ x in cells n j, ∫ y in cells n j, K x y ∂μ ∂μ)
  have hSum (n : ℕ) : (∑ j : Positive n, inner ℂ (v n j) (χ (T (χ (v n j))))) = ∑ j, term n j := by
    calc
      _ = ∑ j : Positive n, term n j := Finset.sum_congr rfl (fun j _ => by
        apply hCell (cells n j) (hMeas n j) _ j.property
        exact fun x hx => hCover n ▸ mem_iUnion.mpr ⟨j.val, hx⟩)
      _ = ∑ j ∈ (Finset.univ : Finset (J n)).filter (fun j => 0 < μ (cells n j)), term n j := by
        simpa only [Finset.subtype_univ] using
          (Finset.sum_subtype_eq_sum_filter (s := (Finset.univ : Finset (J n))) (term n)
            (p := fun j => 0 < μ (cells n j)))
      _ = _ := Finset.sum_subset (Finset.filter_subset _ _) (by
        intro j _ hNot
        have hZero : μ (cells n j) = 0 :=
          le_antisymm (not_lt.mp (fun h => hNot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩))) zero_le
        simp [term, measureReal_def, hZero])
  have hGeom : Tendsto (fun n => ∑ j : Positive n, inner ℂ (v n j) (χ (T (χ (v n j)))))
      atTop (𝓝 (∫ x in C, K x x ∂μ)) := by
    simpa only [hSum, term, measureReal_restrict_apply_univ] using hWhole
  have hOperator := tendsto_finite_projection_rankOne_trace a b (χ.comp (T.comp χ)) χ
    hN hT Positive v hOrtho hProjection hFix
  have hLimit : (∑' i, inner ℂ (b i) (a i)) = ∫ x in C, K x x ∂μ :=
    tendsto_nhds_unique hOperator hGeom
  rw [← hLimit]
  exact (rankOne_series_diagonal_trace a b (χ.comp (T.comp χ)) hN hT basis).2

theorem truncation_kernel_hasSum_of_rankOne_rows {C D : Set X} (hC : MeasurableSet C)
    (hD : IsCompact D) (hCD : C ⊆ D)
    {ι I : Type*} (basis : HilbertBasis ι ℂ (Lp ℂ 2 μ))
    (χ T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (hχRep : ∀ f, ⇑(χ f) =ᵐ[μ] C.indicator f)
    (a b : I → Lp ℂ 2 μ)
    (hN : Summable (fun i => ‖rankOne ℂ (a i) (b i)‖))
    (hT : HasSum (fun i => rankOne ℂ (a i) (b i)) (χ.comp (T.comp χ)))
    (hFix : ∀ i, χ (a i) = a i)
    (K : X → X → ℂ) (hK : ContinuousOn (Function.uncurry K) (D ×ˢ D))
    (hAct : ∀ f : Lp ℂ 2 μ, ∀ᵐ x ∂μ,
      χ (T (χ f)) x = ∫ y, twoSidedTruncationKernel C K x y * f y ∂μ) :
    HasSum (fun i => inner ℂ (basis i) (χ (T (χ (basis i))))) (∫ x in C, K x x ∂μ) := by
  apply truncation_kernel_hasSum_rankOne_diagonal μ hC hD hCD basis χ T hχRep a b hN hT hFix K hK
  intro s hs hSub _
  let A := χ.comp (T.comp χ)
  have hEq : (∫ x in s, ∫ y in s, twoSidedTruncationKernel C K x y ∂μ ∂μ) =
      ∫ x in s, ∫ y in s, K x y ∂μ ∂μ := by
    apply setIntegral_congr_fun hs
    intro x hx
    apply setIntegral_congr_fun hs
    intro y hy
    simp only [twoSidedTruncationKernel, indicator_of_mem (hSub hx), indicator_of_mem (hSub hy)]
  intro u
  change inner ℂ u (A u) = _
  rw [inner_normalizedCellIndicator_kernel μ A (twoSidedTruncationKernel C K) hAct hs, hEq]


end WP.V5.AmbientSpectral
