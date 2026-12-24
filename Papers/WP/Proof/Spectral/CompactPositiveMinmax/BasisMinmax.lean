import Math.Analysis.CompactPositiveMinmax.InclusiveHilbertMinmax
import Papers.WP.Proof.Spectral.CompactPositiveMinmax.FormGraph
import Papers.WP.Proof.Spectral.CompactPositiveMinmax.Specification

noncomputable section
set_option autoImplicit false
open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace WP.V5.Spectral.CompactPositiveMinmax
open WP.Analysis.CompactMinmax WP.V5.Geometry.ConformalNormal WP.V5.MeasuredGeometry
open WP.V5.Spectral.NormalWeakH1 WP.V5.Spectral.NetLowCount WP.V5.Stage1.FermiCollar.ClassicalTargets

/-- Convert a smooth eigensystem of the actual form space to the frozen
inclusive count on the original weak-H¹ trial space. -/
theorem positive_minmax_of_actual_form_basis
    (X : ProperPointedMeasured) [CompactSpace X] [ConnectedSpace X] (W : SmoothRealization X)
    {ι : Type*} (b : HilbertBasis ι ℝ (SurfaceL2 X))
    (w : ι → compactNormalFormSpace X W.toConformalRealization) (a : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hZero : ∀ i j, a i = 0 → a j = 0 → i = j)
    (hNormalize : ∀ i, compactNormalMass X W.toConformalRealization (w i) = b i)
    (hForm : ∀ i u, ⟪w i, u⟫_ℝ =
      (a i + 1) * ⟪b i, compactNormalMass X W.toConformalRealization u⟫_ℝ)
    (f : ι → C(X, ℝ))
    (hSmooth : ∀ i, IsSmoothRealFunction X W.toConformalRealization (f i))
    (hEigen : ∀ i p, positiveLaplacianValue X W.toConformalRealization (f i) p = a i * f i p)
    (hRep : ∀ i, (b i : X → ℝ) =ᵐ[X.measure] (f i : X → ℝ))
    (T : Submodule ℝ (X → ℝ)) [FiniteDimensional ℝ T]
    (Dx Dy : T →ₗ[ℝ] (ℕ → Plane → ℝ))
    (hWeak : ∀ v : T, HasWeakH1Gradient X W.toConformalRealization v.val (Dx v) (Dy v))
    (hDetect : ∀ v : T, v.val =ᵐ[X.measure] 0 → v = 0) {s : ℝ}
    (hRayleigh : ∀ v : T, weakEnergy X W.toConformalRealization (Dx v) (Dy v) ≤
      s * (∫ p, (v.val p) ^ 2 ∂X.measure)) :
    ((Module.finrank ℝ T - 1 : ℕ) : ℕ∞) ≤ positiveEigenCount X W.toConformalRealization s := by
  classical
  let G := W.toConformalRealization
  let F (v : T) := compactWeakForm X W v.val (Dx v) (Dy v) (hWeak v)
  let I : T →ₗ[ℝ] SurfaceL2 X := {
    toFun v := (hWeak v).1.toLp v.val
    map_add' x y := MemLp.toLp_add (hWeak x).1 (hWeak y).1
    map_smul' c x := MemLp.toLp_const_smul c (hWeak x).1 }
  have hI : Function.Injective I := by
    apply (injective_iff_map_eq_zero I).mpr
    intro v hv
    have hAE := (hWeak v).1.coeFn_toLp
    change (I v : X → ℝ) =ᵐ[X.measure] v.val at hAE
    rw [hv] at hAE
    exact hDetect v (hAE.symm.trans (Lp.coeFn_zero ℝ 2 X.measure))
  have hPair (i : ι) (u : compactNormalFormSpace X G) :
      ⟪compactNormalGradient X G (w i), compactNormalGradient X G u⟫_ℝ =
        a i * ⟪b i, compactNormalMass X G u⟫_ℝ := by
    have h := hForm i u
    rw [compactNormalForm_inner, hNormalize] at h
    linarith only [h]
  let P := {i : ι // 0 < a i}
  let e (i : P) : GradientL2 X := (Real.sqrt (a i.1))⁻¹ • compactNormalGradient X G (w i.1)
  have hON : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]
    intro i j
    have h := (orthonormal_iff_ite.mp b.orthonormal i.1 j.1)
    have hPair' := hPair i.1 (w j.1)
    rw [hNormalize j.1, h] at hPair'
    simp only [e, real_inner_smul_left, real_inner_smul_right, hPair']
    by_cases hEq : i = j
    · subst j
      simp only [if_true, mul_one]
      have hSq := Real.sq_sqrt i.2.le
      have hN := (Real.sqrt_pos.mpr i.2).ne'
      field_simp [hN]
      linarith only [hSq]
    · have hval : i.1 ≠ j.1 := fun h => hEq (Subtype.ext h)
      simp [hEq, hval]
  have hWeighted (v : T) := weighted_coefficient_energy a ha (fun i => b.repr (I v) i)
    (compactNormalGradient X G (F v)) e hON (fun i => by
      simp only [e, real_inner_smul_left, hPair, b.repr_apply_apply]
      change (Real.sqrt (a i.1))⁻¹ *
        (a i.1 * ⟪b i.1, I v⟫_ℝ) = Real.sqrt (a i.1) * ⟪b i.1, I v⟫_ℝ
      have hScale : (Real.sqrt (a i.1))⁻¹ * a i.1 = Real.sqrt (a i.1) := by
        calc
          _ = (Real.sqrt (a i.1))⁻¹ * (Real.sqrt (a i.1)) ^ 2 :=
            congrArg ((Real.sqrt (a i.1))⁻¹ * ·) (Real.sq_sqrt i.2.le).symm
          _ = _ := by rw [pow_two, ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr i.2).ne', one_mul]
      rw [← mul_assoc, hScale])
  have hBound (v : T) : (∑' i, a i * (b.repr (I v) i) ^ 2) ≤ s * ‖I v‖ ^ 2 := by
    refine (hWeighted v).2.trans ?_
    rw [compactWeakForm_energy, show ‖I v‖ ^ 2 = ∫ p, (v.val p) ^ 2 ∂X.measure from
      realL2_norm_sq_eq_integral (hWeak v).1]
    exact hRayleigh v
  obtain ⟨embedding⟩ := exists_positive_basis_indices b I hI a ha hZero s
    (fun v => (hWeighted v).1) hBound
  let r := Module.finrank ℝ T - 1
  let index (i : Fin r) : ι := (embedding i).1
  have hInj : Function.Injective index := Subtype.coe_injective.comp embedding.injective
  have hFamily : HasPositiveEigenfamily X G s r := by
    refine ⟨f ∘ index, a ∘ index, fun i => hSmooth (index i),
      (fun i p => hEigen (index i) p), (fun i => (embedding i).2), ?_⟩
    intro i j
    have hEq : (∫ p, f (index i) p * f (index j) p ∂X.measure) =
        ⟪b (index i), b (index j)⟫_ℝ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hRep (index i), hRep (index j)] with p hi hj
      simp [hi, hj, RCLike.inner_apply, mul_comm]
    change (∫ x, f (index i) x * f (index j) x ∂X.measure) = _
    rw [hEq, orthonormal_iff_ite.mp b.orthonormal]
    simp only [hInj.eq_iff]
  exact le_sSup ⟨r, hFamily, rfl⟩

end WP.V5.Spectral.CompactPositiveMinmax
