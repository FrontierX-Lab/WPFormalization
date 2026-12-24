import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.FourierTraceLocalization
import Mathlib.Tactic.FieldSimp

/-! An exact graph symbol identity on the measured compact chart factors
the genuine cutoff through the verified Hilbert–Schmidt operator. -/

noncomputable section
set_option autoImplicit false

open Complex InnerProductSpace MeasureTheory UnitAddTorus

namespace WP.V5.Spectral.SchulzeExact

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

private abbrev TorusL2 := Lp ℂ 2 (Measure.pi fun _ : Fin 2 => AddCircle.haarAddCircle (T := 1))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The true coefficient law identifies a compact graph cutoff with its
inverse-quadratic smoothing applied to the elliptic chart readout. -/
theorem compact_fourier_cutoff_factor (U V : H →L[ℂ] TorusL2)
    (hSymbol : ∀ v i, (mFourierBasis (d := Fin 2)).repr (V v) i =
      (1 + (i 0 : ℂ) ^ 2 + (i 1 : ℂ) ^ 2) * (mFourierBasis (d := Fin 2)).repr (U v) i) :
    U = compactChartFourierSmoothing.comp V := by
  let b := mFourierBasis (d := Fin 2)
  apply ContinuousLinearMap.ext
  intro v
  apply b.repr.injective
  ext i
  change b.repr (U v) i = b.repr (compactChartFourierSmoothing (V v)) i
  rw [compactChartFourierSmoothing_repr,hSymbol]
  let w : ℝ := 1 + (i 0 : ℝ) ^ 2 + (i 1 : ℝ) ^ 2
  have hw : 0 < w := by dsimp only [w]; positivity
  change b.repr (U v) i = ((w⁻¹ : ℝ) : ℂ) *
    ((1 + (i 0 : ℂ) ^ 2 + (i 1 : ℂ) ^ 2) * b.repr (U v) i)
  have hCast : (w : ℂ) = 1 + (i 0 : ℂ) ^ 2 + (i 1 : ℂ) ^ 2 := by
    dsimp only [w]
    push_cast
    rfl
  rw [← hCast,Complex.ofReal_inv,← mul_assoc,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hw.ne'),
    one_mul]

/-- Taking adjoints gives the exact compactly supported negative
resolvent factor used in the localized trace formula. -/
theorem compact_fourier_cutoff_adjoint_factor [CompleteSpace H] (U V : H →L[ℂ] TorusL2)
    (hSymbol : ∀ v i, (mFourierBasis (d := Fin 2)).repr (V v) i =
      (1 + (i 0 : ℂ) ^ 2 + (i 1 : ℂ) ^ 2) * (mFourierBasis (d := Fin 2)).repr (U v) i) :
    U.adjoint = V.adjoint.comp compactChartFourierSmoothing := by
  rw [compact_fourier_cutoff_factor U V hSymbol,ContinuousLinearMap.adjoint_comp,
    compactChartFourierSmoothing_adjoint]

/-- A uniform bound on the actual elliptic chart readouts gives the single
summable majorant required in the varying localized trace theorem. -/
theorem compact_fourier_cutoff_adjoint_uniform_majorant {P : Type*} {E : P → Type*}
    [∀ p, NormedAddCommGroup (E p)] [∀ p, InnerProductSpace ℂ (E p)] [∀ p, CompleteSpace (E p)]
    (U V : ∀ p, E p →L[ℂ] TorusL2) (M : ℝ) (hV : ∀ p, ‖V p‖ ≤ M)
    (hSymbol : ∀ p v i, (mFourierBasis (d := Fin 2)).repr (V p v) i =
      (1 + (i 0 : ℂ) ^ 2 + (i 1 : ℂ) ^ 2) * (mFourierBasis (d := Fin 2)).repr (U p v) i) :
    ∃ b : (Fin 2 → ℤ) → ℝ, Summable b ∧ ∀ i p, ‖(U p).adjoint (mFourierBasis i)‖ ^ 2 ≤ b i := by
  have hAdj (p : P) : ‖(V p).adjoint‖ ≤ M := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact hV p
  obtain ⟨b,hb,hBound⟩ := compactChartFourierSmoothing_uniform_majorant
    (fun p => (V p).adjoint) M hAdj
  refine ⟨b,hb,?_⟩
  intro i p
  rw [compact_fourier_cutoff_adjoint_factor (U p) (V p) (hSymbol p),
    ContinuousLinearMap.comp_apply]
  exact hBound i p

end WP.V5.Spectral.SchulzeExact
