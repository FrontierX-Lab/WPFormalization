import Papers.WP.Proof.AlgebraicGeometry.ActualFieldPointCycleDegree
import Papers.WP.Proof.External.IntersectionTheory

/-! Degree-zero intersection theory on the complex point representing
the ordered stable trinion. Real cycles on the point are identified with their
coefficient at the unique closed point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory
open WP.External

namespace WP.AlgebraicGeometry

/-- Degree identifies real zero-cycles on the actual complex point with
the real line. -/
def actualComplexPointRealCycleDegree :
    AlgebraicCycle (Spec (CommRingCat.of ℂ)) ℝ ≃+ ℝ where
  toFun c := c default
  invFun a := by
    classical
    exact Function.locallyFinsuppWithin.single default a
  left_inv c := by
    classical
    ext x
    rw [Subsingleton.elim x default]
    simp
  right_inv a := by
    classical
    simp
  map_add' _ _ := rfl

/-- The actual real zero-cycle corresponding to the integral fundamental
point with a real coefficient. -/
def actualComplexPointCycle (a : ℝ) :
    AlgebraicCycle (Spec (CommRingCat.of ℂ)) ℝ :=
  actualComplexPointRealCycleDegree.symm
    (a * (actualFieldPointCycleDegree ℂ (actualFieldPointFundamentalCycle ℂ) : ℝ))

@[simp]
theorem actualComplexPointCycle_degree (a : ℝ) :
    actualComplexPointRealCycleDegree (actualComplexPointCycle a) = a := by
  simp [actualComplexPointCycle]

/-- In codimension zero the ring of the actual complex point is the
coefficient ring via the degree equivalence. All positive codimension
classes on the point vanish. -/
def actualTrinionPointClasses : DMClasses.{0} 0 3 where
  Carrier := ℝ
  psi _ := 0
  kappa₁ := 0
  wpClass := 0
  integral := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight
    (actualFieldPointCycleDegree ℂ (actualFieldPointFundamentalCycle ℂ) : ℝ)
  wolpert := by simp
  dimension_vanish m d h := by
    rw [show dimension 0 3 = 0 by decide] at h
    have hpos := Nat.pos_of_ne_zero h
    by_cases hm : m = 0
    · simp only [hm, zero_add] at hpos
      obtain ⟨i, -, hi⟩ := Finset.sum_pos_iff_of_nonneg
        (fun (i : Fin 3) _ => Nat.zero_le (d i)) |>.mp hpos
      have hz : (∏ j : Fin 3, (0 : ℝ) ^ d j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi.ne')
      rw [hz, mul_zero, map_zero]
    · rw [zero_pow hm, zero_mul, map_zero]

theorem actualTrinionPointClasses_integral (a : ℝ) :
    actualTrinionPointClasses.integral a =
      actualComplexPointRealCycleDegree (actualComplexPointCycle a) := by
  change a * (actualFieldPointCycleDegree ℂ (actualFieldPointFundamentalCycle ℂ) : ℝ) = _
  simp

@[simp]
theorem actualTrinionPointClasses_integral_one :
    actualTrinionPointClasses.integral 1 = 1 := by
  change actualTrinionPointClasses.integral (1 : ℝ) = 1
  exact (actualTrinionPointClasses_integral (1 : ℝ)).trans
    (actualComplexPointCycle_degree 1)

/-- The genus-zero three-marked psi bracket is the actual degree of the
fundamental point, with all three cotangent exponents equal to zero. -/
theorem actualTrinionPointClasses_baseZero :
    actualTrinionPointClasses.integral
      (∏ i : Fin 3, (actualTrinionPointClasses.psi i) ^ (0 : ℕ)) = 1 := by
  simpa only [pow_zero, Finset.prod_const_one] using actualTrinionPointClasses_integral_one

private theorem trinion_top_exponents (d : Fin 3 → ℕ)
    (h : ∑ i, d i ≤ dimension 0 3) : d = 0 := by
  have hsum : ∑ i, d i = 0 := by
    exact Nat.le_zero.mp (by simpa [dimension] using h)
  funext i
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Nat.zero_le (d j))).mp hsum i
    (Finset.mem_univ i)

theorem actualTrinionPointClasses_pure (P : WP.PsiTheory) (d : Fin 3 → ℕ)
    (h : ∑ i, d i = dimension 0 3) :
    actualTrinionPointClasses.integral (∏ i, (actualTrinionPointClasses.psi i) ^ d i) =
      WP.pure P 0 (List.ofFn d) := by
  rw [trinion_top_exponents d h.le]
  calc
    _ = 1 := actualTrinionPointClasses_baseZero
    _ = _ := by simp [WP.pure, P.base₀]

private theorem kappaPsiSum_deficit_zero (P : WP.PsiTheory) (g : ℕ) (d : List ℕ)
    (h : WP.deficit g d = 0) : kappaPsiSum P g d = WP.pure P g d := by
  unfold kappaPsiSum
  generalize WP.deficit g d = m at h ⊢
  subst m
  simp [WP.backgrounds_zero, WP.backgroundDegrees]

theorem actualTrinionPointClasses_kappa_psi (P : WP.PsiTheory) (d : Fin 3 → ℕ)
    (h : ∑ i, d i ≤ dimension 0 3) :
    mixedIntegral actualTrinionPointClasses (dimension 0 3 - ∑ i, d i) d /
      (dimension 0 3 - ∑ i, d i).factorial = kappaPsiSum P 0 (List.ofFn d) := by
  rw [trinion_top_exponents d h]
  have hz : WP.deficit 0 (List.ofFn (0 : Fin 3 → ℕ)) = 0 := by decide
  rw [kappaPsiSum_deficit_zero _ _ _ hz]
  norm_num [mixedIntegral, dimension, WP.pure, P.base₀]

end WP.AlgebraicGeometry
