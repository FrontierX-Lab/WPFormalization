import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualOrderedDerivativeConjugation
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualLowerEntireMatrix

/-! Conjugation of the two original spectral equations on the physical ray. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Matrix PainleveBorel PainleveKapaevActual PainleveLowerActual
open scoped Topology ComplexConjugate

/-- Both original Lax matrices intertwine the reflected physical branches. -/
theorem eventually_actualKapaevOrdered_lax_conj : ∀ᶠ a : ℝ in atTop, ∀ lam : ℂ,
    let x := kapaevOrderedDeformation a
    (actualLaxA 0 (conj lam) x).map conj = actualLaxA (-1) lam x ∧
      (actualLaxB 0 (conj lam) x).map conj = actualLaxB (-1) lam x := by
  filter_upwards [eventually_actualKapaevOrderedY_conj,
    eventually_actualKapaevOrdered_derivative_conj] with a hY hD lam
  let x := kapaevOrderedDeformation a
  have hReal : conj x = x := by
    simp only [x, kapaevOrderedDeformation, map_neg, map_mul, map_pow, map_ofNat, conj_ofReal]
  have hY' : conj (actualKapaevY 0 x) = actualKapaevY (-1) x := by
    rw [hY, conj_conj]
  have hD' : conj (deriv (actualKapaevY 0) x) = deriv (actualKapaevY (-1)) x := by
    rw [hD, conj_conj]
  change (actualLaxA 0 (conj lam) x).map conj = actualLaxA (-1) lam x ∧
    (actualLaxB 0 (conj lam) x).map conj = actualLaxB (-1) lam x
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [actualLaxA, actualLaxB, hReal, hY', hD', map_ofNat]

/-- Reflection gives a determinant-minus-one entire frame of the opposite original equation. -/
theorem eventually_actualKapaevOrdered_lower_reflection : ∀ᶠ a : ℝ in atTop, ∀ lam : ℂ,
    let x := kapaevOrderedDeformation a
    let F := fun z => (actualLowerEntireMatrix 0 x (conj z)).map conj
    HasDerivAt F (actualLaxA (-1) lam x * F lam) lam ∧ (F lam).det = -1 := by
  filter_upwards [eventually_actualKapaevOrdered_lax_conj] with a hA lam
  let x := kapaevOrderedDeformation a
  let F := fun z => (actualLowerEntireMatrix 0 x (conj z)).map conj
  change HasDerivAt F (actualLaxA (-1) lam x * F lam) lam ∧ (F lam).det = -1
  constructor
  · have h := hasDerivAt_pi.mp (actualLowerEntireMatrix_hasDerivAt 0 x (conj lam))
    apply hasDerivAt_pi.mpr
    intro i
    apply hasDerivAt_pi.mpr
    intro j
    have hij := hasDerivAt_conj_reflection (hasDerivAt_pi.mp (h i) j)
    have hMul : (actualLaxA 0 (conj lam) x * actualLowerEntireMatrix 0 x (conj lam)).map conj =
        actualLaxA (-1) lam x * F lam := by
      rw [Matrix.map_mul (f := conj), (hA lam).1]
    have hEntry := congrArg (fun M : Mat2 => M i j) hMul
    change conj ((actualLaxA 0 (conj lam) x * actualLowerEntireMatrix 0 x (conj lam)) i j) =
      (actualLaxA (-1) lam x * F lam) i j at hEntry
    exact hij.congr_deriv hEntry
  · change ((actualLowerEntireMatrix 0 x (conj lam)).map conj).det = -1
    calc
      _ = conj (actualLowerEntireMatrix 0 x (conj lam)).det :=
        (RingHom.map_det (starRingEnd ℂ) _).symm
      _ = -1 := by rw [actualLowerEntireMatrix_det, map_neg, map_one]

end WP.Analysis.PainleveKapaevSaddleActual
