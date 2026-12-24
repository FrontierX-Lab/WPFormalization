import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.FourierCompactOperatorFactor
import Mathlib.Analysis.Normed.Operator.Extend

/-! The compactly supported graph readout extends to the true inverse
operator. Injectivity of the compact smoothing supplies its linearity. -/

noncomputable section
set_option autoImplicit false

open Complex MeasureTheory UnitAddTorus

namespace WP.V5.Spectral.SchulzeExact

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

private abbrev TorusL2 :=
  Lp ℂ 2 (Measure.pi fun _ : Fin 2 => AddCircle.haarAddCircle (T := 1))

private theorem compact_fourier_smoothing_injective :
    Function.Injective compactChartFourierSmoothing := by
  let b := mFourierBasis (d := Fin 2)
  intro x y h
  apply b.repr.injective
  ext i
  have hI := congrArg (fun v => b.repr v i) h
  change b.repr (compactChartFourierSmoothing x) i = b.repr (compactChartFourierSmoothing y) i at hI
  rw [compactChartFourierSmoothing_repr,compactChartFourierSmoothing_repr] at hI
  let w : ℝ := 1 + (i 0 : ℝ) ^ 2 + (i 1 : ℝ) ^ 2
  change ((w⁻¹ : ℝ) : ℂ) * b.repr x i = ((w⁻¹ : ℝ) : ℂ) * b.repr y i at hI
  have hw : 0 < w := by dsimp only [w]; positivity
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (inv_ne_zero hw.ne')) hI

private theorem compact_fourier_smoothing_of_repr (u v : TorusL2)
    (h : ∀ i, (mFourierBasis (d := Fin 2)).repr v i = (1 + (i 0 : ℂ) ^ 2 + (i 1 : ℂ) ^ 2) *
      (mFourierBasis (d := Fin 2)).repr u i) : u = compactChartFourierSmoothing v := by
  let b := mFourierBasis (d := Fin 2)
  let U := ContinuousLinearMap.toSpanSingleton ℂ u
  let V := ContinuousLinearMap.toSpanSingleton ℂ v
  have hAll (a : ℂ) (i : Fin 2 → ℤ) : b.repr (V a) i =
      (1 + (i 0 : ℂ) ^ 2 + (i 1 : ℂ) ^ 2) * b.repr (U a) i := by
    change b.repr (a • v) i = _ * b.repr (a • u) i
    simp only [map_smul]
    change a * b.repr v i = (1 + (i 0 : ℂ) ^ 2 + (i 1 : ℂ) ^ 2) * (a * b.repr u i)
    rw [h i,mul_left_comm]
  have hEq := compact_fourier_cutoff_factor U V hAll
  have hEval := congrArg (fun T : ℂ →L[ℂ] TorusL2 => T 1) hEq
  simpa only [U,V,ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply_one] using
    hEval

/-- A bounded elliptic companion on the dense shifted compact-core range
is the actual bounded factor on the full Hilbert space. Its linearity
and agreement with the compact cutoff follow from the Fourier symbol. -/
theorem compact_fourier_cutoff_factor_of_dense_core {G H : Type*}
    [AddCommGroup G] [Module ℂ G] [NormedAddCommGroup H] [NormedSpace ℂ H]
    (e : G →ₗ[ℂ] H) (hDense : DenseRange e) (U : H →L[ℂ] TorusL2)
    (C : ℝ) (hC : 0 ≤ C)
    (hRead : ∀ x : G, ∃ v : TorusL2, ‖v‖ ≤ C * ‖e x‖ ∧
      ∀ i, (mFourierBasis (d := Fin 2)).repr v i = (1 + (i 0 : ℂ) ^ 2 + (i 1 : ℂ) ^ 2) *
        (mFourierBasis (d := Fin 2)).repr (U (e x)) i) :
    ∃ V : H →L[ℂ] TorusL2, ‖V‖ ≤ C ∧ U = compactChartFourierSmoothing.comp V := by
  let W (x : G) := (hRead x).choose
  let Q := compactChartFourierSmoothing
  have hNorm (x : G) : ‖W x‖ ≤ C * ‖e x‖ := (hRead x).choose_spec.1
  have hQ (x : G) : Q (W x) = U (e x) :=
    (compact_fourier_smoothing_of_repr _ _ (hRead x).choose_spec.2).symm
  let L : G →ₗ[ℂ] TorusL2 := {
    toFun := W
    map_add' := fun x y => compact_fourier_smoothing_injective (by
      change Q (W (x + y)) = Q (W x + W y)
      rw [map_add,hQ,hQ,hQ,map_add,map_add])
    map_smul' := fun a x => compact_fourier_smoothing_injective (by
      change Q (W (a • x)) = Q (a • W x)
      rw [map_smul,hQ,hQ,map_smul,map_smul]) }
  let V := L.extendOfNorm e
  have hV (x : G) : V (e x) = W x := LinearMap.extendOfNorm_eq hDense ⟨C,hNorm⟩ x
  refine ⟨V,V.opNorm_le_bound hC (LinearMap.norm_extendOfNorm_apply_le hDense C hNorm),?_⟩
  apply ContinuousLinearMap.ext
  have hEq : (U : H → TorusL2) = (Q.comp V : H → TorusL2) := by
    apply hDense.equalizer U.continuous (Q.comp V).continuous
    funext x
    change U (e x) = Q (V (e x))
    rw [hV,hQ]
  exact congrFun hEq

end WP.V5.Spectral.SchulzeExact
