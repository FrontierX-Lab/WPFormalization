import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassAffineSmooth
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassMarkedComplement
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassMarkedSmooth

/-! A short Weierstrass cubic with nonzero discriminant is smooth on the original scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory MvPolynomial
open WP.Geometry.Prestable
open scoped WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable (K : Type) [Field K] (A B : K)

private abbrev C₀ := normalizedChartRing K A B 2
private abbrev X₀ := normalizedChartVariable K A B 2 0
private abbrev Y₀ := normalizedChartVariable K A B 2 1

private theorem affine_equation : Y₀ K A B ^ 2 =
    X₀ K A B ^ 3 + algebraMap K (C₀ K A B) A * X₀ K A B + algebraMap K (C₀ K A B) B := by
  have h := normalizedChart_equation K A B 2
  rw [← normalizedChart_eval K A B 2] at h
  simp only [equation, map_sub, map_mul, map_pow, eval₂Hom_X', eval₂Hom_C,
    normalizedChartVariable_self, one_pow, mul_one] at h
  linear_combination h

variable [CharZero K]

/-- A prime containing the original partial derivatives forces the ground discriminant to vanish. -/
theorem affine_discriminant_zero_of_partials (p : Spec (CommRingCat.of (C₀ K A B)))
    (hy : 2 * Y₀ K A B ∈ p.asIdeal)
    (hx : -(3 * X₀ K A B ^ 2 + algebraMap K (C₀ K A B) A) ∈ p.asIdeal) :
    4 * A ^ 3 + 27 * B ^ 2 = 0 := by
  let Q := C₀ K A B ⧸ p.asIdeal
  let : p.asIdeal.IsPrime := p.isPrime
  let f := Ideal.Quotient.mk p.asIdeal
  let k := f.comp (algebraMap K (C₀ K A B))
  have hK : Function.Injective k := k.injective
  have h₂ : (2 : Q) ≠ 0 := by
    intro h
    have hh : k (2 : K) = k 0 := calc
      _ = (2 : Q) := by simp only [map_ofNat]
      _ = 0 := h
      _ = k 0 := (map_zero k).symm
    exact (by norm_num : (2 : K) ≠ 0) (hK hh)
  let x := f (X₀ K A B)
  let y := f (Y₀ K A B)
  have hY : 2 * y = 0 := by
    simpa only [map_mul, map_ofNat] using Ideal.Quotient.eq_zero_iff_mem.mpr hy
  have hy₀ : y = 0 := (mul_eq_zero.mp hY).resolve_left h₂
  have hX : 3 * x ^ 2 + k A = 0 := by
    have h := Ideal.Quotient.eq_zero_iff_mem.mpr hx
    change 3 * f (X₀ K A B) ^ 2 + f (algebraMap K (C₀ K A B) A) = 0
    simpa only [map_neg, map_add, map_mul, map_pow, map_ofNat, neg_eq_zero] using h
  have hA : k A = -(3 * x ^ 2) := by linear_combination hX
  have hCubic : y ^ 2 = x ^ 3 + k A * x + k B := by
    change f (Y₀ K A B) ^ 2 = f (X₀ K A B) ^ 3 +
      f (algebraMap K (C₀ K A B) A) * f (X₀ K A B) + f (algebraMap K (C₀ K A B) B)
    simpa only [map_add, map_mul, map_pow] using congrArg f (affine_equation K A B)
  have hB : k B = 2 * x ^ 3 := by
    rw [hy₀, hA, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hCubic
    linear_combination -hCubic
  apply hK
  simp only [map_add, map_mul, map_pow, map_ofNat, map_zero, hA, hB]
  ring

/-- A nonzero discriminant makes the original proper short cubic smooth everywhere. -/
theorem projectiveCurve_smoothAt_of_discriminant_ne_zero (hDisc : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (x : projectiveCurve K A B) : SmoothAt (toBase K A B) x := by
  classical
  by_cases hOpen : x ∈ chartOpen K A B 2
  · let : IsOpenImmersion (intoCurve K A B 2) := by unfold intoCurve; infer_instance
    have hRange : (intoCurve K A B 2).opensRange = chartOpen K A B 2 :=
      Proj.opensRange_awayι (grading K A B) (variableClass K A B 2)
        (variableClass_degree_one K A B 2) Nat.zero_lt_one
    obtain ⟨p, rfl⟩ := hRange.symm ▸ hOpen
    let E := Scheme.Spec.mapIso (normalizedChartEquiv K A B 2).toCommRingCatIso.op
    obtain ⟨q, rfl⟩ := E.hom.surjective p
    apply affine_smoothAt_of_partial_notMem K A B q
    by_contra! hBoth
    exact hDisc (affine_discriminant_zero_of_partials K A B q hBoth.1 hBoth.2)
  · have hMark : x ∈ Set.range (mark K A B) :=
      (range_mark_eq_complement_affineChart K A B).symm ▸ hOpen
    obtain ⟨p, rfl⟩ := hMark
    let T := SmoothMarkRing K A B
    let f := smoothMarkIntoCurve K A B
    let a := smoothMarkLift K A B p
    refine ⟨Spec (CommRingCat.of T), f, smoothMarkIntoCurve_isOpenImmersion K A B, a, ?_,
      smoothMarkIntoCurve_relativeDimensionOne K A B⟩
    exact congrArg (fun g : Spec (CommRingCat.of K) ⟶ projectiveCurve K A B => g p)
      (smoothMarkLift_factor K A B)

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
