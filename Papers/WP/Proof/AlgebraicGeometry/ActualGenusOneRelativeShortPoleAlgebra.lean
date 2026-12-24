import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeGenusOneCubicCoordinateRing
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassChartAlgebras
import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeShortWeierstrassCoordinates

/-! The original normalized pole ladder determines the short affine algebra over the base ring. -/

noncomputable section
set_option autoImplicit false

open scoped BigOperators
open Polynomial

namespace WP.AlgebraicGeometry.MarkedCurves

open WeierstrassProjective RelativeGenusOne

variable {R A B C : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
  [Algebra R A] [Algebra R B] [Algebra R C]

private theorem adjoin_shortChanges (u v d : R) (x y : B)
    (hGen : Algebra.adjoin R ({x, y} : Set B) = ⊤) :
    Algebra.adjoin R ({x + algebraMap R B d,
      y - algebraMap R B u * x - algebraMap R B v} : Set B) = ⊤ := by
  let x' := x + algebraMap R B d
  let y' := y - algebraMap R B u * x - algebraMap R B v
  let S := Algebra.adjoin R ({x', y'} : Set B)
  have hx' : x' ∈ S := Algebra.subset_adjoin (by simp)
  have hy' : y' ∈ S := Algebra.subset_adjoin (by simp)
  have hx : x ∈ S := by
    simpa [x'] using S.sub_mem hx' (S.algebraMap_mem d)
  have hy : y ∈ S := by
    have h := S.add_mem (S.add_mem hy' (S.mul_mem (S.algebraMap_mem u) hx)) (S.algebraMap_mem v)
    change (y - algebraMap R B u * x - algebraMap R B v) +
      algebraMap R B u * x + algebraMap R B v ∈ S at h
    convert h using 1
    ring
  have hS : Algebra.adjoin R ({x, y} : Set B) ≤ S := by
    apply Algebra.adjoin_le
    intro a ha
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl
    · exact hx
    · exact hy
  rw [hGen] at hS
  exact top_unique hS

private theorem shortChanges_poleNumerators
    (r : A →ₐ[R] C) (s : B →ₐ[R] C) (t : A) (u v d : R) (x y : B) (a b : A)
    (hx : ActualPoleNumerator r s t 2 x (1 + t * a))
    (hy : ActualPoleNumerator r s t 3 y (1 + t * b)) :
    ActualPoleNumerator r s t 2 (x + algebraMap R B d) (1 + t * (a + t * algebraMap R A d)) ∧
    ActualPoleNumerator r s t 3 (y - algebraMap R B u * x - algebraMap R B v)
      (1 + t * (b - algebraMap R A u * (1 + t * a) - t ^ 2 * algebraMap R A v)) := by
  unfold ActualPoleNumerator at hx hy ⊢
  simp only [map_add, map_sub, map_one, map_mul, map_pow, AlgHom.commutes] at hx hy ⊢
  constructor
  · linear_combination hx
  · linear_combination hy - (r t * algebraMap R C u) * hx

set_option maxHeartbeats 1450000 in
-- Normalizing the two generators preserves their actual pole leading terms.
/-- On the original two affine opens, the normalized simple-pole obstruction and the
exhaustion by finite pole order identify the entire complementary algebra with the actual
short affine cubic and identify its two normalized coordinates. -/
theorem exists_actualRelativeShortPoleAlgebra [Nontrivial R]
    (r : A →ₐ[R] C) (s : B →ₐ[R] C) (ε : A →ₐ[R] R) (t : A)
    (hUnit : IsUnit (r t)) (hInjective : Function.Injective r)
    (hKer : RingHom.ker ε.toRingHom = Ideal.span {t})
    (hConstant : ∀ f, ActualPoleOrderLE r s t 0 f → ∃ c : R, algebraMap R B c = f)
    (hLower : ∀ f, ActualPoleOrderLE r s t 1 f → ActualPoleOrderLE r s t 0 f)
    (hExhaust : ∀ f, ∃ n, ActualPoleOrderLE r s t n f)
    (x y : B) (a b : A)
    (hx : ActualPoleNumerator r s t 2 x (1 + t * a))
    (hy : ActualPoleNumerator r s t 3 y (1 + t * b))
    (invTwo invThree : R) (hTwo : 2 * invTwo = 1) (hThree : 3 * invThree = 1) :
    ∃ (a₀ b₀ : R) (x' y' : B) (a' b' : A),
      ActualPoleNumerator r s t 2 x' (1 + t * a') ∧
      ActualPoleNumerator r s t 3 y' (1 + t * b') ∧
      (y' ^ 2 = x' ^ 3 + algebraMap R B a₀ * x' + algebraMap R B b₀) ∧
      ∃ e : zChartAlgebra a₀ b₀ ≃ₐ[R] B,
        ∀ p : Polynomial (Polynomial R), e (AdjoinRoot.mk (zChartPolynomial a₀ b₀) p) =
          actualGenusOneCubicEvaluation x' y' p := by
  have ht : ε t = 0 := by
    change t ∈ RingHom.ker ε.toRingHom
    rw [hKer]
    exact Ideal.mem_span_singleton_self t
  have ha : ε (1 + t * a) = 1 := by simp [ht]
  have hb : ε (1 + t * b) = 1 := by simp [ht]
  have hWeight := actualPoleOrderLE_mem_span_weightMonomials
    r s ε t hUnit hKer hConstant hLower x y (1 + t * a) (1 + t * b) hx hy ha hb
  obtain ⟨c, hc⟩ := exists_actualPolePrimitiveCubic
    r s ε t hUnit hKer hConstant hLower x y (1 + t * a) (1 + t * b) hx hy ha hb
  have hGen : Algebra.adjoin R ({x, y} : Set B) = ⊤ := by
    apply top_unique
    intro f _
    obtain ⟨n, hn⟩ := hExhaust f
    exact actualPoleOrderLE_mem_adjoin x y (hWeight n f hn)
  obtain ⟨u, v, d, a₀, b₀, _, _, _, hEq⟩ :=
    exists_actualRelativeShortWeierstrassCoordinates invTwo invThree hTwo hThree c x y hc
  let x' := x + algebraMap R B d
  let y' := y - algebraMap R B u * x - algebraMap R B v
  let a' := a + t * algebraMap R A d
  let b' := b - algebraMap R A u * (1 + t * a) - t ^ 2 * algebraMap R A v
  obtain ⟨hx', hy'⟩ := shortChanges_poleNumerators r s t u v d x y a b hx hy
  have hIndependent : LinearIndependent R
      (Sum.elim (fun n : ℕ => x' ^ n) (fun n : ℕ => x' ^ n * y')) :=
    actualPoleMonomials_linearIndependent r s ε t hInjective ht x' y'
      (1 + t * a') (1 + t * b') hx' hy' (by simp [ht]) (by simp [ht])
  have hRelation : actualGenusOneCubicEvaluation x' y' (zChartPolynomial a₀ b₀) = 0 := by
    simp only [zChartPolynomial, map_sub, map_pow, map_add, map_mul,
      actualGenusOneCubicEvaluation_first, actualGenusOneCubicEvaluation_second, aeval_X, aeval_C]
    exact sub_eq_zero.mpr hEq
  have hDegree : (zChartPolynomial a₀ b₀).natDegree = 2 := natDegree_X_pow_sub_C
  let e := actualGenusOneCubicCoordinateRingEquivOfRelation x' y' (zChartPolynomial a₀ b₀)
    (zChartPolynomial_monic a₀ b₀) hDegree hRelation hIndependent
    (adjoin_shortChanges u v d x y hGen)
  exact ⟨a₀, b₀, x', y', a', b', hx', hy', hEq, e, fun _ => rfl⟩

end WP.AlgebraicGeometry.MarkedCurves
