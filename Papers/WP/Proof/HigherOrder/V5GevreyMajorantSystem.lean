import Papers.WP.Proof.HigherOrder.PolynomialMajorantSystem
import Papers.WP.Proof.HigherOrder.PolynomialSubstitution
import Papers.WP.Proof.HigherOrder.RationalMajorantAlgebra

set_option autoImplicit false

/-! The v5 C1 rational majorant is realized by a genuine nonnegative seven-variable
polynomial system, with auxiliary Q,V,W resolving its three denominators.
Only the existing registered analytic implicit-function theorem is used for convergence. -/
noncomputable section
namespace WP.HigherOrder.V5
open PowerSeries

/-- U=bt C²G², with component order Q,V,E,C,H,W,G. -/
def gevreyLossArgument (b : ℕ) : AuxiliaryMajorantPolynomial :=
  MvPolynomial.C b * MvPolynomial.X none * auxiliaryUnit 3 ^ 2 * auxiliaryUnit 6 ^ 2

def gevreyMajorantPolynomial (b : ℕ) (i : Fin 7) : AuxiliaryMajorantPolynomial :=
  let t := MvPolynomial.X none
  let Q := auxiliaryUnit 0
  let V := auxiliaryUnit 1
  let E := auxiliaryUnit 2
  let C := auxiliaryUnit 3
  let G := auxiliaryUnit 6
  let U := gevreyLossArgument b
  match i.val with
  | 0 => MvPolynomial.C b * t * Q
  | 1 => U * V
  | 2 => MvPolynomial.C b * Q * E * (t * C * G + U ^ 2 * V)
  | 3 => MvPolynomial.C b * (auxiliaryVariable 0 + auxiliaryVariable 2 +
      auxiliaryVariable 0 * auxiliaryVariable 2)
  | 4 => MvPolynomial.C b * auxiliaryVariable 2 + MvPolynomial.C b * Q * U * V
  | 5 => auxiliaryVariable 3 * auxiliaryUnit 5
  | _ => MvPolynomial.C b * auxiliaryFourProductTail

def gevreyMajorantSystem (b : ℕ) (i : Fin 7) : MvPowerSeries (Option (Fin 7)) ℝ :=
  ((gevreyMajorantPolynomial b i).map (Nat.castRingHom ℝ) : MvPowerSeries (Option (Fin 7)) ℝ)

lemma gevreyMajorantSystem_nonnegative (b : ℕ) (i : Fin 7) (α : Option (Fin 7) →₀ ℕ) :
    0 ≤ MvPowerSeries.coeff α (gevreyMajorantSystem b i) := by
  rw [gevreyMajorantSystem, MvPolynomial.coeff_coe, MvPolynomial.coeff_map]
  exact Nat.cast_nonneg _

lemma gevreyMajorantPolynomial_zero (b : ℕ) (i : Fin 7) :
    (gevreyMajorantPolynomial b i).coeff 0 = 0 := by
  change MvPolynomial.constantCoeff (gevreyMajorantPolynomial b i) = 0
  fin_cases i <;> simp [gevreyMajorantPolynomial, gevreyLossArgument, auxiliaryUnit,
    auxiliaryVariable, auxiliaryFourProductTail]

lemma gevreyMajorantSystem_zero (b : ℕ) (i : Fin 7) :
    MvPowerSeries.coeff 0 (gevreyMajorantSystem b i) = 0 := by
  rw [gevreyMajorantSystem, MvPolynomial.coeff_coe, MvPolynomial.coeff_map,
    gevreyMajorantPolynomial_zero]
  simp

private lemma derivative_constant_is_linear_coefficient (P : AuxiliaryMajorantPolynomial) (l : Fin 7) :
    MvPolynomial.constantCoeff (MvPolynomial.pderiv (some l) P) =
      P.coeff (Finsupp.single (some l) 1) := by
  rw [MvPolynomial.constantCoeff_eq, MvPolynomial.coeff_pderiv]
  simp

lemma gevreyMajorantPolynomial_triangular (b : ℕ) (i l : Fin 7) (hil : i.val ≤ l.val) :
    (gevreyMajorantPolynomial b i).coeff (Finsupp.single (some l) 1) = 0 := by
  rw [← derivative_constant_is_linear_coefficient]
  fin_cases i <;> fin_cases l
  all_goals norm_num at hil
  all_goals simp [gevreyMajorantPolynomial, gevreyLossArgument, auxiliaryUnit,
    auxiliaryVariable, auxiliaryFourProductTail, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow]

lemma gevreyMajorantSystem_triangular (b : ℕ) (i l : Fin 7) (hil : i.val ≤ l.val) :
    MvPowerSeries.coeff (Finsupp.single (some l) 1) (gevreyMajorantSystem b i) = 0 := by
  rw [gevreyMajorantSystem, MvPolynomial.coeff_coe, MvPolynomial.coeff_map,
    gevreyMajorantPolynomial_triangular b i l hil]
  simp

lemma gevreyMajorantSystem_convergent (b : ℕ) : ∃ r : ℝ, 0 < r ∧ ∀ i : Fin 7,
    Summable (fun α : Option (Fin 7) →₀ ℕ =>
      MvPowerSeries.coeff α (gevreyMajorantSystem b i) * r ^ multiDegree α) := by
  refine ⟨1, by norm_num, ?_⟩
  intro i
  simp only [one_pow, mul_one, gevreyMajorantSystem, MvPolynomial.coeff_coe]
  apply summable_of_hasFiniteSupport
  exact (((gevreyMajorantPolynomial b i).map (Nat.castRingHom ℝ)).support.finite_toSet).subset
    (fun α hα => MvPolynomial.mem_support_iff.mpr hα)

/-- The new v5 majorant has actual nonnegative exponentially bounded coefficients.
This is not yet the domination theorem for the canonical geometric hierarchy. -/
lemma gevreyMajorantSolution_exists (b : ℕ) :
    ∃ U : Fin 7 → PowerSeries ℝ, zeroConstant U ∧ formalFixedPoint (gevreyMajorantSystem b) U ∧
      (∀ i j, 0 ≤ PowerSeries.coeff j (U i)) ∧
      ∃ C B : ℝ, 0 < C ∧ 0 < B ∧ ∀ i j, PowerSeries.coeff j (U i) ≤ C * B ^ j := by
  obtain ⟨U, h0, hfixed, _hunique, hpos, C, ρ, hC, hρ, hbound, _hsum, _hdom⟩ :=
    analytic_majorant 7 (gevreyMajorantSystem b) (gevreyMajorantSystem_nonnegative b)
      (gevreyMajorantSystem_zero b) (gevreyMajorantSystem_triangular b)
      (gevreyMajorantSystem_convergent b)
  exact ⟨U, h0, hfixed, hpos, C, ρ⁻¹, hC, inv_pos.mpr hρ, hbound⟩

def gevreySolutionUnit (U : Fin 7 → WP.HigherOrder.Series) (i : Fin 7) : WP.HigherOrder.Series := 1 + U i

def gevreySolutionLossArgument (b : ℕ) (U : Fin 7 → WP.HigherOrder.Series) : WP.HigherOrder.Series :=
  PowerSeries.C (b : ℝ) * PowerSeries.X * gevreySolutionUnit U 3 ^ 2 * gevreySolutionUnit U 6 ^ 2

lemma gevreyMajorantFixedPoint_eval (b : ℕ) (U : Fin 7 → WP.HigherOrder.Series)
    (h0 : zeroConstant U) (hfixed : formalFixedPoint (gevreyMajorantSystem b) U) (i : Fin 7) :
    U i = MvPolynomial.eval₂ PowerSeries.C (Majorant.argumentSeries U)
      ((gevreyMajorantPolynomial b i).map (Nat.castRingHom ℝ)) := by
  ext j
  exact (hfixed i j).trans (Majorant.substitutionCoeff_polynomial _ U h0 j)

lemma gevreyMajorant_fixed_equations (b : ℕ) (U : Fin 7 → WP.HigherOrder.Series)
    (h0 : zeroConstant U) (hfixed : formalFixedPoint (gevreyMajorantSystem b) U) :
    let Q := gevreySolutionUnit U 0
    let V := gevreySolutionUnit U 1
    let E := gevreySolutionUnit U 2
    let C := gevreySolutionUnit U 3
    let H := gevreySolutionUnit U 4
    let W := gevreySolutionUnit U 5
    let G := gevreySolutionUnit U 6
    let L := gevreySolutionLossArgument b U
    Q = 1 + PowerSeries.C (b : ℝ) * PowerSeries.X * Q ∧
    V = 1 + L * V ∧
    E = 1 + PowerSeries.C (b : ℝ) * Q * E * (PowerSeries.X * C * G + L ^ 2 * V) ∧
    C = 1 + PowerSeries.C (b : ℝ) * (Q * E - 1) ∧
    H = 1 + PowerSeries.C (b : ℝ) * (E - 1) + PowerSeries.C (b : ℝ) * Q * L * V ∧
    W = 1 + (C - 1) * W ∧ G = 1 + PowerSeries.C (b : ℝ) * (Q * H * C * W - 1) := by
  have h (i : Fin 7) := gevreyMajorantFixedPoint_eval b U h0 hfixed i
  have hQ := h 0
  have hV := h 1
  have hE := h 2
  have hC := h 3
  have hH := h 4
  have hW := h 5
  have hG := h 6
  simp only [gevreyMajorantPolynomial, gevreyLossArgument, auxiliaryUnit, auxiliaryVariable,
    auxiliaryFourProductTail] at hQ hV hE hC hH hW hG
  simp [Majorant.argumentSeries, MvPolynomial.eval₂_map] at hQ hV hE hC hH hW hG
  have hb : (b : WP.HigherOrder.Series) = PowerSeries.C (b : ℝ) :=
    (map_natCast (PowerSeries.C : ℝ →+* WP.HigherOrder.Series) b).symm
  simp only [hb] at hQ hV hE hC hH hW hG
  dsimp only [gevreySolutionUnit, gevreySolutionLossArgument]
  constructor
  · linear_combination hQ
  constructor
  · linear_combination hV
  constructor
  · linear_combination hE
  constructor
  · linear_combination hC
  constructor
  · linear_combination hH
  constructor
  · linear_combination hW
  · linear_combination hG

/-- The three auxiliary units are exactly the printed rational denominators. -/
lemma gevreyMajorant_resolvents (b : ℕ) (U : Fin 7 → WP.HigherOrder.Series)
    (h0 : zeroConstant U) (hfixed : formalFixedPoint (gevreyMajorantSystem b) U) :
    gevreySolutionUnit U 0 = (1 - PowerSeries.C (b : ℝ) * PowerSeries.X)⁻¹ ∧
    gevreySolutionUnit U 1 = (1 - gevreySolutionLossArgument b U)⁻¹ ∧
    gevreySolutionUnit U 5 = (2 - gevreySolutionUnit U 3)⁻¹ := by
  obtain ⟨hQ, hV, _hE, _hC, _hH, hW, _hG⟩ := gevreyMajorant_fixed_equations b U h0 hfixed
  have hC0 : PowerSeries.constantCoeff (gevreySolutionUnit U 3) = 1 := by
    have hz : PowerSeries.constantCoeff (U 3) = 0 :=
      by simpa only [← PowerSeries.coeff_zero_eq_constantCoeff] using h0 3
    simp [gevreySolutionUnit, hz]
  have hL0 : PowerSeries.constantCoeff (gevreySolutionLossArgument b U) = 0 := by
    simp [gevreySolutionLossArgument]
  refine ⟨?_, ?_, inverse_cusp_majorant_eq_of_equation _ _ hC0 hW⟩
  · apply (PowerSeries.eq_inv_iff_mul_eq_one (by simp)).mpr
    linear_combination hQ
  · apply (PowerSeries.eq_inv_iff_mul_eq_one (by simp [hL0])).mpr
    linear_combination hV

/-- Exactly the four rational equations of v5 C1, on the same constructed solution. -/
lemma gevreyMajorant_printed_equations (b : ℕ) (U : Fin 7 → WP.HigherOrder.Series)
    (h0 : zeroConstant U) (hfixed : formalFixedPoint (gevreyMajorantSystem b) U) :
    let Q := (1 - PowerSeries.C (b : ℝ) * PowerSeries.X)⁻¹
    let E := gevreySolutionUnit U 2
    let C := gevreySolutionUnit U 3
    let H := gevreySolutionUnit U 4
    let G := gevreySolutionUnit U 6
    let L := PowerSeries.C (b : ℝ) * PowerSeries.X * C ^ 2 * G ^ 2
    E = 1 + PowerSeries.C (b : ℝ) * Q * E *
      (PowerSeries.X * C * G + L ^ 2 * (1 - L)⁻¹) ∧
    C = 1 + PowerSeries.C (b : ℝ) * (Q * E - 1) ∧
    H = 1 + PowerSeries.C (b : ℝ) * (E - 1) + PowerSeries.C (b : ℝ) * Q * L * (1 - L)⁻¹ ∧
    G = 1 + PowerSeries.C (b : ℝ) * (Q * H * C * (2 - C)⁻¹ - 1) := by
  obtain ⟨hQ, hV, hW⟩ := gevreyMajorant_resolvents b U h0 hfixed
  obtain ⟨_hq, _hv, hE, hC, hH, _hw, hG⟩ := gevreyMajorant_fixed_equations b U h0 hfixed
  rw [hQ, hV] at hE hH
  rw [hQ] at hC
  rw [hQ, hW] at hG
  exact ⟨hE, hC, hH, hG⟩

#print axioms gevreyMajorantSystem_triangular
#print axioms gevreyMajorantSolution_exists
#print axioms gevreyMajorant_printed_equations

end WP.HigherOrder.V5
