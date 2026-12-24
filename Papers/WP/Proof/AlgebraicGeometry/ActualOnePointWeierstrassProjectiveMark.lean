import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassProjectiveScheme
import Mathlib.RingTheory.MvPolynomial.Ideal

/-! The original infinity mark and the two covering charts of the actual short cubic. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial
open scoped WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable (R : Type*) [CommRing R] (A B : R)

abbrev chartOpen (i : Fin 3) : (projectiveCurve R A B).Opens :=
  Proj.basicOpen (grading R A B) (variableClass R A B i)

abbrev chartRing (i : Fin 3) := Away (grading R A B) (variableClass R A B i)

def chartGround (i : Fin 3) : R →+* chartRing R A B i :=
  (fromZeroRingHom (grading R A B) _).comp (algebraMap R (grading R A B 0))

def intoCurve (i : Fin 3) : Spec (CommRingCat.of (chartRing R A B i)) ⟶ projectiveCurve R A B :=
  Proj.awayι (grading R A B) (variableClass R A B i) (variableClass_degree_one R A B i) Nat.zero_lt_one

theorem intoCurve_toBase (i : Fin 3) : intoCurve R A B i ≫ toBase R A B =
    Spec.map (CommRingCat.ofHom (chartGround R A B i)) := by
  rw [intoCurve, toBase, ← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
  rfl

def markHomogeneousEvaluation : CoordinateRing R A B →ₐ[R] R :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval ![0, 1, 0]) (by
    change equationIdeal R A B ≤ RingHom.ker (MvPolynomial.aeval ![0, 1, (0 : R)]).toRingHom
    rw [equationIdeal, Ideal.span_le]
    rintro _ h
    obtain rfl := Set.mem_singleton_iff.mp h
    change (MvPolynomial.aeval ![0, 1, (0 : R)]) (equation R A B) = 0
    simp [equation])

@[simp] theorem markHomogeneousEvaluation_variable (i : Fin 3) :
    markHomogeneousEvaluation R A B (variableClass R A B i) = ![0, 1, 0] i := by
  change (MvPolynomial.aeval ![0, 1, (0 : R)]) (X i) = _
  exact MvPolynomial.aeval_X _ _

private def markLocalization (t : CoordinateRing R A B) (ht : markHomogeneousEvaluation R A B t = 1) :
    Localization.Away t →+* R :=
  Localization.awayLift (markHomogeneousEvaluation R A B).toRingHom t
    (by change IsUnit (markHomogeneousEvaluation R A B t); rw [ht]; exact isUnit_one)

/-- Mark evaluation on any homogeneous localization whose denominator is one at the mark. -/
def markEvaluationOnChart (t : CoordinateRing R A B) (ht : markHomogeneousEvaluation R A B t = 1) :
    Away (grading R A B) t →+* R :=
  (markLocalization R A B t ht).comp (algebraMap _ (Localization.Away t))

theorem markEvaluationOnChart_fraction (t : CoordinateRing R A B) (ht : markHomogeneousEvaluation R A B t = 1)
    (ht₁ : t ∈ grading R A B 1) (n : ℕ) (a : CoordinateRing R A B) (ha : a ∈ grading R A B (n • (1 : ℕ))) :
    markEvaluationOnChart R A B t ht (Away.mk (grading R A B) ht₁ n a ha) = markHomogeneousEvaluation R A B a := by
  let f := (markHomogeneousEvaluation R A B).toRingHom
  have hmul : f t * (1 : R) = 1 := (mul_one _).trans ht
  change markLocalization R A B t ht (Localization.mk a ⟨t ^ n, n, rfl⟩) = f a
  unfold markLocalization
  simpa only [one_pow, mul_one] using Localization.awayLift_mk f t a 1 hmul n

/-- The actual coordinate evaluation at `X/Y = Z/Y = 0` on the marked chart. -/
def markChartEvaluation : chartRing R A B 1 →+* R :=
  markEvaluationOnChart R A B (variableClass R A B 1) (by simp)

/-- An actual homogeneous fraction at the mark evaluates to its numerator at `[0:1:0]`. -/
theorem markChartEvaluation_fraction (n : ℕ) (a : CoordinateRing R A B)
    (ha : a ∈ grading R A B (n • (1 : ℕ))) :
    markChartEvaluation R A B (Away.mk (grading R A B) (variableClass_degree_one R A B 1) n a ha) =
      markHomogeneousEvaluation R A B a := by
  exact markEvaluationOnChart_fraction R A B _ _ _ n a ha

theorem markChartEvaluation_ground (r : R) : markChartEvaluation R A B (chartGround R A B 1 r) = r := by
  let f := (markHomogeneousEvaluation R A B).toRingHom
  let y := variableClass R A B 1
  have hY : markHomogeneousEvaluation R A B y = 1 := markHomogeneousEvaluation_variable R A B 1
  have hy : f y * (1 : R) = 1 := (mul_one _).trans hY
  change markLocalization R A B y hY (Localization.mk (algebraMap R (CoordinateRing R A B) r)
    ⟨y ^ 0, 0, rfl⟩) = r
  unfold markLocalization
  rw [Localization.awayLift_mk f y _ 1 hy 0, pow_zero, mul_one]
  exact (markHomogeneousEvaluation R A B).commutes r

/-- The actual infinity section `[0:1:0]` of the short Weierstrass cubic. -/
def mark : Spec (CommRingCat.of R) ⟶ projectiveCurve R A B :=
  Spec.map (CommRingCat.ofHom (markChartEvaluation R A B)) ≫ intoCurve R A B 1

theorem mark_section : mark R A B ≫ toBase R A B = 𝟙 _ := by
  rw [mark, Category.assoc, intoCurve_toBase, ← Spec.map_comp]
  have h : CommRingCat.ofHom (chartGround R A B 1) ≫ CommRingCat.ofHom (markChartEvaluation R A B) =
      𝟙 (CommRingCat.of R) := CommRingCat.hom_ext (RingHom.ext (markChartEvaluation_ground R A B))
  rw [h, Spec.map_id]

theorem mark_isClosedImmersion : IsClosedImmersion (mark R A B) := by
  let p := toBase R A B
  let s := mark R A B
  let : IsProper p := toBase_isProper R A B
  let : IsIso (s ≫ p) := by
    change IsIso (mark R A B ≫ toBase R A B)
    rw [mark_section]
    infer_instance
  let f := Limits.pullback.lift (𝟙 _) s (Category.id_comp (s ≫ p))
  let g := Limits.pullback.snd (s ≫ p) p
  have : IsClosedImmersion f := inferInstance
  have : IsIso g := inferInstance
  have h : f ≫ g = mark R A B := Limits.pullback.lift_snd _ _ _
  rw [← h]
  infer_instance

private theorem positive_mem_variables (n : ℕ) (hn : 0 < n) (p : Ambient R) (hp : p.IsHomogeneous n) :
    p ∈ Ideal.span (Set.range (MvPolynomial.X : Fin 3 → Ambient R)) := by
  classical
  rw [← Set.image_univ]
  apply MvPolynomial.mem_ideal_span_X_image.mpr
  intro m hm
  have hd : ∑ i, m i = n := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact hp (MvPolynomial.mem_support_iff.mp hm)
  by_contra h
  push Not at h
  have hm0 : m = 0 := Finsupp.ext fun i => h i (Set.mem_univ i)
  simp only [hm0, Finsupp.coe_zero, Pi.zero_apply, Finset.sum_const_zero] at hd
  omega

theorem irrelevant_le_variables : (HomogeneousIdeal.irrelevant (grading R A B)).toIdeal ≤
    Ideal.span (Set.range (variableClass R A B)) := by
  rw [HomogeneousIdeal.toIdeal_irrelevant_le]
  intro n hn a ha
  obtain ⟨p, hp, hpa⟩ := ha
  change Ideal.Quotient.mk (equationIdeal R A B) p = a at hpa
  subst a
  change Ideal.Quotient.mk (equationIdeal R A B) p ∈
    Ideal.span (Set.range ((Ideal.Quotient.mk (equationIdeal R A B)) ∘ (X : Fin 3 → Ambient R)))
  rw [Set.range_comp, ← Ideal.map_span]
  exact Ideal.mem_map_of_mem (Ideal.Quotient.mk (equationIdeal R A B)) (positive_mem_variables R n hn p hp)

theorem chartOpen_cover : (⨆ i : Fin 3, chartOpen R A B i) = ⊤ :=
  Proj.iSup_basicOpen_eq_top (grading R A B) (variableClass R A B) (irrelevant_le_variables R A B)

/-- The actual `Y` and `Z` charts cover the cubic. If both vanish in a
homogeneous prime, its cubic relation forces `X` to vanish there as well. -/
theorem markAndAffineCharts_cover : chartOpen R A B 1 ⊔ chartOpen R A B 2 = ⊤ := by
  classical
  apply top_unique
  intro z _
  let p : ProjectiveSpectrum (grading R A B) := z
  let X₀ := variableClass R A B 0
  let Y₀ := variableClass R A B 1
  let Z₀ := variableClass R A B 2
  let J := p.asHomogeneousIdeal.toIdeal
  change z ∈ chartOpen R A B 1 ∨ z ∈ chartOpen R A B 2
  rw [chartOpen, chartOpen, Proj.mem_basicOpen, Proj.mem_basicOpen]
  change Y₀ ∉ J ∨ Z₀ ∉ J
  by_contra! h
  have h₂ : Z₀ ^ 2 ∈ J := by rw [pow_two]; exact J.mul_mem_left _ h.2
  have h₃ : Z₀ ^ 3 ∈ J := by simpa only [pow_succ Z₀ 2] using J.mul_mem_right Z₀ h₂
  have he : X₀ ^ 3 = Y₀ ^ 2 * Z₀ - algebraMap R (CoordinateRing R A B) A * X₀ * Z₀ ^ 2 -
      algebraMap R (CoordinateRing R A B) B * Z₀ ^ 3 := by
    have hEq := equation_in_coordinateRing R A B
    change Y₀ ^ 2 * Z₀ - X₀ ^ 3 - algebraMap R (CoordinateRing R A B) A * X₀ * Z₀ ^ 2 -
      algebraMap R (CoordinateRing R A B) B * Z₀ ^ 3 = 0 at hEq
    linear_combination -hEq
  have hPow : X₀ ^ 3 ∈ J := by
    rw [he]
    exact J.sub_mem (J.sub_mem (J.mul_mem_left _ h.2) (J.mul_mem_left _ h₂)) (J.mul_mem_left _ h₃)
  have hX : X₀ ∈ J := by
    rw [show X₀ ^ 3 = (X₀ * X₀) * X₀ by ring] at hPow
    rcases p.isPrime.mem_or_mem hPow with hX₂ | hX
    · exact (p.isPrime.mem_or_mem hX₂).elim id id
    · exact hX
  apply p.not_irrelevant_le
  exact (irrelevant_le_variables R A B).trans (Ideal.span_le.mpr (by
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hX
    · exact h.1
    · exact h.2))

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
