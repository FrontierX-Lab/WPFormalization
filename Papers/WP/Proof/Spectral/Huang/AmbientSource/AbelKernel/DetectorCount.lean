import Papers.WP.Proof.Spectral.Huang.AmbientSource.AbelKernel.SourceKernel
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Papers.WP.Proof.Spectral.Huang.AmbientSource.AbelKernel.TruncationHilbertDiagonal
import Papers.WP.Proof.Geometry.ActualIntrinsicCompletion.Presentation
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualTraceTargets.DetectorCountFromTrace
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualTraceTargets.DetectorTargets


noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace WP.V5.AmbientSpectral

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-- A bounded measurable kernel defines its actual integral operator on
finite-measure `L²`. Rows are paired with the same `L²` vectors; the
definition needs no pointwise evaluation map on the output Hilbert space. -/
theorem exists_boundedKernelL2 (K : X → X → ℂ) (hK : Measurable (Function.uncurry K))
    (C : ℝ) (hC : 0 ≤ C) (hBound : ∀ x y, ‖K x y‖ ≤ C) :
    ∃ T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ, ∀ u : Lp ℂ 2 μ,
      ⇑(T u) =ᵐ[μ] fun x => ∫ y, K x y * u y ∂μ := by
  let H := Lp ℂ 2 μ
  let D := (measureUnivNNReal μ : ℝ) ^ ((2 : ℝ≥0∞).toReal⁻¹)
  have hD : 0 ≤ D := Real.rpow_nonneg (by positivity) _
  let conjK (x y : X) := star (K x y)
  have hConj (x : X) : MemLp (conjK x) 2 μ := by
    apply MemLp.of_bound (C := C)
    · exact (Complex.continuous_conj.measurable.comp (hK.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
    · exact Filter.Eventually.of_forall (fun y => by simpa only [conjK, norm_star] using hBound x y)
  let vec (x : X) : H := (hConj x).toLp (conjK x)
  have hVec (x : X) : ‖vec x‖ ≤ D * C :=
    Lp.norm_le_of_ae_bound hC ((hConj x).coeFn_toLp.mono fun y hy => by
      change ‖(hConj x).toLp (conjK x) y‖ ≤ C
      rw [hy]
      change ‖star (K x y)‖ ≤ C
      simpa only [norm_star] using hBound x y)
  let row (u : H) (x : X) : ℂ := inner ℂ (vec x) u
  have hRow (u : H) (x : X) : row u x = ∫ y, K x y * u y ∂μ := by
    change inner ℂ (vec x) u = _
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(hConj x).coeFn_toLp] with y hy
    rw [show vec x y = conjK x y from hy, RCLike.inner_apply]
    simp [conjK, mul_comm]
  have hRowBound (u : H) (x : X) : ‖row u x‖ ≤ (D * C) * ‖u‖ :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hVec x) (norm_nonneg u))
  have hRows (u : H) : MemLp (row u) 2 μ := by
    have hInt : AEStronglyMeasurable (fun p : X × X => K p.1 p.2 * u p.2) (μ.prod μ) :=
      hK.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable u).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)
    have hMeas : AEStronglyMeasurable (row u) μ :=
      hInt.integral_prod_right'.congr (Filter.Eventually.of_forall fun x => (hRow u x).symm)
    exact MemLp.of_bound hMeas ((D * C) * ‖u‖) (Filter.Eventually.of_forall (hRowBound u))
  let map : H →ₗ[ℂ] H := {
    toFun := fun u => (hRows u).toLp (row u)
    map_add' := by
      intro u v
      rw [← MemLp.toLp_add]
      apply (MemLp.toLp_eq_toLp_iff _ _).mpr
      exact Filter.Eventually.of_forall (fun x => inner_add_right (vec x) u v)
    map_smul' := by
      intro c u
      apply Lp.ext
      filter_upwards [(hRows (c • u)).coeFn_toLp, (hRows u).coeFn_toLp,
        Lp.coeFn_smul c ((hRows u).toLp (row u))] with x hcu hu hsmul
      change ((hRows (c • u)).toLp (row (c • u))) x =
        (c • (hRows u).toLp (row u)) x
      rw [hcu, hsmul, Pi.smul_apply, hu]
      exact inner_smul_right (vec x) u c }
  have hNorm (u : H) : ‖map u‖ ≤ (D * (D * C)) * ‖u‖ := by
    have h := Lp.norm_le_of_ae_bound (mul_nonneg (mul_nonneg hD hC) (norm_nonneg u))
      ((hRows u).coeFn_toLp.mono fun x hx => by rw [hx]; exact hRowBound u x)
    change ‖map u‖ ≤ D * ((D * C) * ‖u‖) at h
    simpa only [mul_assoc] using h
  refine ⟨map.mkContinuous (D * (D * C)) hNorm, fun u => ?_⟩
  exact (hRows u).coeFn_toLp.trans (Filter.Eventually.of_forall (hRow u))

/-- Equality of the kernel form on a dense set of test vectors identifies
the bounded Hilbert operator and its rows on all of the original `L²`. -/
theorem ae_kernel_of_dense_matrix (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (K : X → X → ℂ) (hK : Measurable (Function.uncurry K)) (C : ℝ) (hC : 0 ≤ C)
    (hBound : ∀ x y, ‖K x y‖ ≤ C) {A : Set (Lp ℂ 2 μ)} (hA : Dense A)
    (hMatrix : ∀ v ∈ A, ∀ u ∈ A,
      inner ℂ v (T u) = ∫ x, inner ℂ (v x) (∫ y, K x y * u y ∂μ) ∂μ) :
    ∀ u : Lp ℂ 2 μ, ⇑(T u) =ᵐ[μ] fun x => ∫ y, K x y * u y ∂μ := by
  obtain ⟨S, hS⟩ := exists_boundedKernelL2 μ K hK C hC hBound
  have hSame : (T : Lp ℂ 2 μ → Lp ℂ 2 μ) = S := by
    refine Continuous.ext_on hA T.continuous S.continuous ?_
    intro u hu
    have hCoeff : (fun v : Lp ℂ 2 μ => inner ℂ v (T u)) = fun v => inner ℂ v (S u) := by
      refine Continuous.ext_on hA (continuous_id.inner continuous_const)
        (continuous_id.inner continuous_const) ?_
      intro v hv
      change inner ℂ v (T u) = inner ℂ v (S u)
      rw [hMatrix v hv u hu, L2.inner_def]
      apply integral_congr_ae
      exact (hS u).mono fun x hx =>
        congrArg (fun z => inner ℂ (v x) z) hx.symm
    have hZero : inner ℂ (T u - S u) (T u - S u) = 0 := by
      rw [inner_sub_right, congrFun hCoeff (T u - S u), sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hZero)
  intro u
  have hu : T u = S u := congrFun hSame u
  rw [hu]
  exact hS u

end WP.V5.AmbientSpectral


noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal InnerProductSpace

namespace WP.V5.AmbientSpectral

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
private theorem real_multiplier (φ : X → ℝ) (hφ : Measurable φ) (hOne : ∀ x, ‖φ x‖ ≤ 1) :
    ∃ M : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ,
      (∀ f : Lp ℂ 2 μ, ⇑(M f) =ᵐ[μ] fun x => φ x • f x) ∧
      ∀ f g : Lp ℂ 2 μ, inner ℂ f (M g) = inner ℂ (M f) g := by
  let E := Lp ℂ 2 μ
  have hMeas (f : E) : AEStronglyMeasurable (fun x => φ x • f x) μ :=
    hφ.aestronglyMeasurable.smul (Lp.aestronglyMeasurable f)
  have hNorm (f : E) (x : X) : ‖φ x • f x‖ ≤ ‖f x‖ := by
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hOne x)
  have hMem (f : E) : MemLp (fun x => φ x • f x) 2 μ :=
    (Lp.memLp f).of_le (hMeas f) (Filter.Eventually.of_forall (hNorm f))
  let M₀ (f : E) : E := (hMem f).toLp (fun x => φ x • f x)
  have hCoe (f : E) : ⇑(M₀ f) =ᵐ[μ] fun x => φ x • f x := (hMem f).coeFn_toLp
  let M₁ : E →ₗ[ℂ] E := {
    toFun := M₀
    map_add' := by
      intro f g
      apply Lp.ext
      filter_upwards [hCoe (f + g), hCoe f, hCoe g, Lp.coeFn_add f g, Lp.coeFn_add (M₀ f) (M₀ g)]
        with x hfg hf hg h1 h2
      change M₀ (f + g) x = (M₀ f + M₀ g) x
      simp only [hfg, h1, h2, Pi.add_apply, hf, hg, smul_add]
    map_smul' := by
      intro c f
      apply Lp.ext
      filter_upwards [hCoe (c • f), hCoe f, Lp.coeFn_smul c f, Lp.coeFn_smul c (M₀ f)]
        with x hcf hf h1 h2
      change M₀ (c • f) x = (c • M₀ f) x
      rw [hcf, h1, h2, Pi.smul_apply, Pi.smul_apply, hf, smul_comm] }
  have hOp (f : E) : ‖M₁ f‖ ≤ 1 * ‖f‖ := by
    change ‖(hMem f).toLp (fun x => φ x • f x)‖ ≤ _
    rw [one_mul, Lp.norm_toLp, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
      (eLpNorm_mono_ae (hMeas f) (Filter.Eventually.of_forall (hNorm f)))
  let M := M₁.mkContinuous 1 hOp
  refine ⟨M, hCoe, fun f g => ?_⟩
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hCoe f, hCoe g] with x hf hg
  change inner ℂ (f x) (M₀ g x) = inner ℂ (M₀ f x) (g x)
  rw [hf, hg, inner_smul_left_eq_smul, inner_smul_right_eq_smul]

variable [TopologicalSpace X] [BorelSpace X] [SecondCountableTopology X] [T2Space X]
  [NormalSpace X] [RegularSpace X] [LocallyCompactSpace X]
  [μ.WeaklyRegular]

/-- The same cutoff on both sides of a physical operator has the restricted
kernel formula on all `L²`, once its uncompressed matrix coefficients are
known on bounded continuous representatives. -/
theorem cutoff_kernel_of_boundedContinuous_matrix {K₀ : Set X} (hK₀ : IsCompact K₀)
    (T χ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (hχ : ∀ u : Lp ℂ 2 μ, ⇑(χ u) =ᵐ[μ] K₀.indicator u)
    (K : X → X → ℂ) (hK : Continuous (Function.uncurry K))
    (hMatrix : ∀ (u v : X → ℂ) (hU : MemLp u 2 μ) (hV : MemLp v 2 μ),
      Continuous u → Continuous v → (∃ M : ℝ, ∀ x, ‖u x‖ ≤ M) → (∃ N : ℝ, ∀ x, ‖v x‖ ≤ N) →
      inner ℂ (hV.toLp v) (T (hU.toLp u)) =
        ∫ x, inner ℂ (v x) (∫ y, K x y * u y ∂μ) ∂μ) :
    ∀ u : Lp ℂ 2 μ, ⇑(χ (T (χ u))) =ᵐ[μ]
      K₀.indicator (fun x => ∫ y in K₀, K x y * u y ∂μ) := by
  classical
  obtain ⟨φ, hφK, _, hCompact, hφIcc⟩ :=
    exists_continuous_one_zero_of_isCompact (t := ∅) hK₀ isClosed_empty (disjoint_empty _)
  have hφOne (x : X) : ‖φ x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hφIcc x).1]
    exact (hφIcc x).2
  obtain ⟨M, hM, hInnerM⟩ := real_multiplier μ φ φ.continuous.measurable hφOne
  let E := Lp ℂ 2 μ
  let Tφ : E →L[ℂ] E := M.comp (T.comp M)
  let Kφ (x y : X) : ℂ := φ x • (φ y • K x y)
  have hKφ : Continuous (Function.uncurry Kφ) :=
    (φ.continuous.comp continuous_fst).smul ((φ.continuous.comp continuous_snd).smul hK)
  have hCompactK : IsCompact (tsupport φ ×ˢ tsupport φ) := IsCompact.prod hCompact hCompact
  obtain ⟨D, hD⟩ := hCompactK.exists_bound_of_continuousOn hK.continuousOn
  have hBound (x y : X) : ‖Kφ x y‖ ≤ max D 0 := by
    by_cases hx : x ∈ tsupport φ
    · by_cases hy : y ∈ tsupport φ
      · change ‖φ x • (φ y • K x y)‖ ≤ _
        rw [norm_smul, norm_smul]
        exact (mul_le_of_le_one_left (by positivity) (hφOne x)).trans
          ((mul_le_of_le_one_left (norm_nonneg _) (hφOne y)).trans
            ((hD (x, y) ⟨hx, hy⟩).trans (le_max_left _ _)))
      · simp [Kφ, image_eq_zero_of_notMem_tsupport hy]
    · simp [Kφ, image_eq_zero_of_notMem_tsupport hx]
  let e := BoundedContinuousFunction.toLp (E := ℂ) 2 μ ℂ
  have hDense : Dense (range e) :=
    BoundedContinuousFunction.toLp_denseRange (E := ℂ) (𝕜 := ℂ) (μ := μ) (p := 2) (by norm_num)
  have hφMul (u : X →ᵇ ℂ) : MemLp (fun x => φ x • u x) 2 μ :=
    MemLp.of_bound (φ.continuous.smul u.continuous).aestronglyMeasurable ‖u‖
      (Filter.Eventually.of_forall fun x => by
        rw [norm_smul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hφOne x)).trans (u.norm_coe_le_norm x))
  have hMrep (u : X →ᵇ ℂ) : M (e u) = (hφMul u).toLp (fun x => φ x • u x) := by
    apply Lp.ext
    filter_upwards [hM (e u), BoundedContinuousFunction.coeFn_toLp 2 μ ℂ u, (hφMul u).coeFn_toLp]
      with x hu hx hY
    rw [hu, hx, hY]
  have hRows : ∀ u : E, ⇑(Tφ u) =ᵐ[μ] fun x => ∫ y, Kφ x y * u y ∂μ := by
    apply ae_kernel_of_dense_matrix μ Tφ Kφ hKφ.measurable (max D 0) (le_max_right _ _) hBound hDense
    rintro _ ⟨v, rfl⟩ _ ⟨u, rfl⟩
    change inner ℂ (e v) (M (T (M (e u)))) = _
    rw [hInnerM, hMrep, hMrep]
    have hFrom := hMatrix (fun x => φ x • u x) (fun x => φ x • v x) (hφMul u) (hφMul v)
      (φ.continuous.smul u.continuous) (φ.continuous.smul v.continuous)
      ⟨‖u‖, fun x => by rw [norm_smul]; exact
        (mul_le_of_le_one_left (norm_nonneg _) (hφOne x)).trans (u.norm_coe_le_norm x)⟩
      ⟨‖v‖, fun x => by rw [norm_smul]; exact
        (mul_le_of_le_one_left (norm_nonneg _) (hφOne x)).trans (v.norm_coe_le_norm x)⟩
    rw [hFrom]
    apply integral_congr_ae
    filter_upwards [BoundedContinuousFunction.coeFn_toLp 2 μ ℂ v] with x hv
    rw [hv, inner_smul_left_eq_smul, ← inner_smul_right_eq_smul, ← integral_smul]
    congr 1
    apply integral_congr_ae
    filter_upwards [BoundedContinuousFunction.coeFn_toLp 2 μ ℂ u] with y hu
    rw [hu]
    simp only [Kφ, Complex.real_smul]
    ring
  have hMχ (u : E) : M (χ u) = χ u := by
    apply Lp.ext
    filter_upwards [hM (χ u), hχ u] with x h1 h2
    rw [h1, h2]
    by_cases hx : x ∈ K₀
    · rw [hφK hx, Pi.one_apply, one_smul]
    · simp [indicator_of_notMem hx]
  have hχM (u : E) : χ (M u) = χ u := by
    apply Lp.ext
    filter_upwards [hχ (M u), hχ u, hM u] with x h1 h2 h3
    rw [h1, h2]
    by_cases hx : x ∈ K₀
    · simp [indicator_of_mem hx, h3, hφK hx]
    · simp [indicator_of_notMem hx]
  intro u
  rw [show χ (T (χ u)) = χ (Tφ (χ u)) by
    change _ = χ (M (T (M (χ u))))
    rw [hMχ, hχM]]
  filter_upwards [hχ (Tφ (χ u)), hRows (χ u)] with x h1 h2
  rw [h1]
  by_cases hx : x ∈ K₀
  · rw [indicator_of_mem hx, indicator_of_mem hx, h2, ← integral_indicator hK₀.isClosed.measurableSet]
    apply integral_congr_ae
    filter_upwards [hχ u] with y hy
    rw [hy]
    by_cases hyK : y ∈ K₀
    · simp [Kφ, hφK hx, hφK hyK, indicator_of_mem hyK]
    · simp [indicator_of_notMem hyK]
  · simp [indicator_of_notMem hx]

end WP.V5.AmbientSpectral


noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z

open MeasureTheory Set
open scoped CStarAlgebra ENNReal InnerProductSpace
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Spectral WP.V5.Spectral.DetectorProof

namespace WP.V5.AmbientSpectral

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  {hc : CompleteAmbient A} (B : SourceBundle A hc) (W : ClassicalWPSource B)
  (g n : ℕ) (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0))

local notation "S" => BorderedGeometry.surface (AmbientRealization.model A g n X)
local notation "E" => Lp ℂ 2 (QuotientSurface.area S)

/-- The original physical compressed polynomial acts by its actual two-sided
Abel kernel on every vector of the same original ambient Hilbert space. -/
theorem actualHuangPolynomial_cutoff_Abel_rows (hn : 1 ≤ n)
    (b : HuangBump) (p : Polynomial ℝ) (Y : ℝ) (hY : 1 ≤ Y) :
    let C := truncation A B W g n hs X Y
    let χ := actualTruncationCutoff A B W g n hs X Y hY
    let T := actualHuangPolynomial A B W g n hs X hn b p
    let f := huangPolynomialTest b (Polynomial.X * p)
    let K := fun x y => (originalSourceAbelKernel A B W g n hs X f x y : ℂ)
    ∀ u : E, ∀ᵐ x ∂(S).area, χ (T (χ u)) x = ∫ y, twoSidedTruncationKernel C K x y * u y ∂(S).area := by
  intro C χ T f K
  letI : IsFiniteMeasure (S).area := ⟨lt_top_iff_ne_top.mpr (S).finite_area⟩
  letI : ProperSpace (S).Point := WP.V5.Stage1.IntrinsicCompletion.quotient_surface_proper S
  obtain ⟨R, hR, hSmooth, hEven, hf, _, _, _⟩ := huangBruin_radial_multiplier_data b p
  have hCompact : IsCompact C := actual_truncation_compact A B W g n hs X Y hY
  have hMeas : MeasurableSet C := hCompact.isClosed.measurableSet
  have hK : Continuous (Function.uncurry K) := Complex.continuous_ofReal.comp
    (originalSourceAbelKernel_continuous A B W g n hs X f hSmooth hEven hR hf)
  have hχRep (u : E) : ⇑(χ u) =ᵐ[(S).area] C.indicator u :=
    actualTruncationCutoff_coe A B W g n hs X Y hY u
  have hRows := cutoff_kernel_of_boundedContinuous_matrix (S).area hCompact T χ hχRep K hK (by
    intro u v hU hV hu hv hMu hNv
    obtain ⟨M, hM⟩ := hMu
    obtain ⟨N, hN⟩ := hNv
    exact actualHuangPolynomial_inner_eq_sourceAbelKernel A B W g n hs X hn b p u v hu hv
      M N hM hN hU hV)
  intro u
  filter_upwards [hRows u] with x hx
  rw [hx]
  by_cases hxC : x ∈ C
  · rw [indicator_of_mem hxC, ← integral_indicator hMeas]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun y => by
      by_cases hy : y ∈ C <;> simp [twoSidedTruncationKernel, hxC, hy])
  · simp [twoSidedTruncationKernel, hxC]

/-- The full geometric diagonal is the Hilbert sum on the original common
truncation, for any positive exact physical Huang polynomial. -/
theorem actualHuangPolynomial_hasSum_full_diagonal (hn : 1 ≤ n)
    (b : HuangBump) (p : Polynomial ℝ) (L : ℝ) (Q : ℕ) (hL : 0 ≤ L)
    (hPositive : ∀ x ∈ Icc 0 (huangMultiplierA b), 0 ≤ (Polynomial.X * p).eval x)
    {ι : Type z} (basis : HilbertBasis ι ℂ E) :
    let Y := truncationHeight L Q
    let hY := truncationHeight_ge_one L Q hL
    let χ := actualTruncationCutoff A B W g n hs X Y hY
    let T := actualHuangPolynomial A B W g n hs X hn b p
    HasSum (fun i => inner ℂ (basis i) (χ (T (χ (basis i)))))
      ((actualTrace A B W g n hs X b Q p L : ℝ) : ℂ) := by
  intro Y hY χ T
  letI : IsFiniteMeasure (S).area := ⟨lt_top_iff_ne_top.mpr (S).finite_area⟩
  letI : ProperSpace (S).Point := WP.V5.Stage1.IntrinsicCompletion.quotient_surface_proper S
  let C := truncation A B W g n hs X Y
  let f := huangPolynomialTest b (Polynomial.X * p)
  let K (x y : (S).Point) : ℂ := originalSourceAbelKernel A B W g n hs X f x y
  obtain ⟨R, hR, hSmooth, hEven, hf, _, _, _⟩ := huangBruin_radial_multiplier_data b p
  have hK : Continuous (Function.uncurry K) := Complex.continuous_ofReal.comp
    (originalSourceAbelKernel_continuous A B W g n hs X f hSmooth hEven hR hf)
  have hCompact : IsCompact C := actual_truncation_compact A B W g n hs X Y hY
  have hPos : 0 ≤ T := by
    obtain ⟨U, hU, hSquare, _⟩ := actual_huang_polynomial_sqrt A B W g n hs X hn b p hPositive
    calc
      (0 : E →L[ℂ] E) ≤ star U * U := star_mul_self_nonneg _
      _ = T := by rw [hU.star_eq, hSquare]
  have hχRep (u : E) : ⇑(χ u) =ᵐ[(S).area] C.indicator u :=
    actualTruncationCutoff_coe A B W g n hs X Y hY u
  have hχ := actualTruncationCutoff_selfAdjoint A B W g n hs X Y hY
  have hIdem := actualTruncationCutoff_idempotent A B W g n hs X Y hY
  have hRows : ∀ u : E, ∀ᵐ x ∂(S).area,
      χ (T (χ u)) x = ∫ y, twoSidedTruncationKernel C K x y * u y ∂(S).area :=
    actualHuangPolynomial_cutoff_Abel_rows A B W g n hs X hn b p Y hY
  have hFull := truncation_kernel_hasSum_of_rows (S).area hCompact.isClosed.measurableSet hCompact
    (Subset.rfl : C ⊆ C) basis χ T hχ hIdem hχRep hPos K hK.continuousOn hRows
  have hDiagonal : (∫ x in C, K x x ∂(S).area) =
      ((actualTrace A B W g n hs X b Q p L : ℝ) : ℂ) := by
    change (∫ x in C, (originalSourceAbelKernel A B W g n hs X f x x : ℂ) ∂(S).area) = _
    rw [integral_complex_ofReal, originalSourceAbelKernel_cutoff_diagonal A B W g n hs X b p L Q]
  rwa [hDiagonal] at hFull

end WP.V5.AmbientSpectral

namespace WP.V5.Spectral.ActualTraceReview

open WP.V5.AmbientSpectral

/-- The frozen pointwise detector follows from the original polynomial
kernel and same-surface cutoff Hilbert diagonal. -/
theorem pointwiseBinomialCount_of_original_kernel {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) : pointwiseBinomialCountTarget G H A B W := by
  intro S R b L hL _ ε hε hεq g n Q hg hn hDegree X
  have hs : WP.Stable g n := by unfold WP.Stable; omega
  have hQ : 1 ≤ Q := by
    have h₂ : 2 ≤ detectorWindowDegree b ε := le_max_left _ _
    have hW : detectorWindowDegree b ε ≤ detectorDegreeThreshold b L ε := le_max_left _ _
    omega
  let p := detectorQuotient (huangMultiplierA b) (detectorTheta b ε) Q
  obtain ⟨_, _, _, _, hFamily⟩ := actual_j12_detector_scalar_family b ε L hε hεq hL
  obtain ⟨_, _, _, hPoly, hPositive, _⟩ := hFamily Q hQ
  have hp : ∀ x ∈ Icc 0 (huangMultiplierA b), 0 ≤ (Polynomial.X * p).eval x := by
    intro x hx
    change Polynomial.X * p = _ at hPoly
    rw [hPoly]
    exact (hPositive x hx).1
  obtain ⟨_, basis, _⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 (A.ambient.model g n X).surface.area)
  have hFull := actualHuangPolynomial_hasSum_full_diagonal A.ambient B W g n hs X hn b p L Q
    (zero_le_one.trans hL) hp basis
  exact actual_j27_count_from_full_diagonal A B W S R g n Q hs hn X b L ε hL hε hεq
    hDegree basis hFull

end WP.V5.Spectral.ActualTraceReview
