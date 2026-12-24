import Papers.WP.Proof.AlgebraicGeometry.ActualWeightedProjectiveVectorChart

/-! The actual point of a weighted projective chart is independent of its unit denominator. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R S ι : Type} [CommRing R] [CommRing S] [Algebra R S] (d : ℕ)

private abbrev G := weightedHomogeneousSubmodule R (fun _ : ι => d)
local instance : GradedAlgebra (G (R := R) (ι := ι) d) := weightedGradedAlgebra _ _
local notation "W" => G (R := R) (ι := ι) d

private theorem point_product (v : ι → S) {r s t : MvPolynomial ι R} {e n : ℕ}
    (hr : r ∈ W e) (hs : s ∈ W n) (he : 0 < e) (ht : t = r * s)
    (ru : IsUnit (aeval v r)) (tu : IsUnit (aeval v t)) :
    actualWeightedProjectiveChartPoint d v tu (ht ▸ SetLike.mul_mem_graded hr hs)
        (he.trans_le (Nat.le_add_right e n)) =
      actualWeightedProjectiveChartPoint d v ru hr he := by
  subst t
  let a := actualWeightedProjectiveChartEvaluation d v (r * s) tu
  let b := actualWeightedProjectiveChartEvaluation d v r ru
  let f := awayMap W hs (show r * s = r * s from rfl)
  have h : a.comp f = b := by
    apply RingHom.ext
    intro x
    obtain ⟨k, p, hp, rfl⟩ := Away.mk_surjective W hr x
    change a (f (Away.mk W hr k p hp)) = b (Away.mk W hr k p hp)
    change a (awayMap W hs rfl (Away.mk W hr k p hp)) = _
    rw [awayMap_mk]
    apply (tu.pow k).mul_left_inj.mp
    have hz : p * s ^ k ∈ W (k • (e + n)) := by
      rw [smul_add]
      exact SetLike.mul_mem_graded hp (SetLike.pow_mem_graded k hs)
    have hh := actualWeightedProjectiveChartEvaluation_ratio_pow d v tu
      (SetLike.mul_mem_graded hr hs) k hz
    have h₀ := actualWeightedProjectiveChartEvaluation_ratio_pow d v ru hr k hp
    change b (Away.mk W hr k p hp) * (aeval v r) ^ k = aeval v p at h₀
    rw [hh, map_mul, map_pow, map_mul, mul_pow, ← mul_assoc, h₀]
  change Spec.map (CommRingCat.ofHom a) ≫ Proj.awayι W (r * s)
      (SetLike.mul_mem_graded hr hs) (he.trans_le (Nat.le_add_right e n)) =
    Spec.map (CommRingCat.ofHom b) ≫ Proj.awayι W r hr he
  have hf : Spec.map (CommRingCat.ofHom f) ≫ Proj.awayι W r hr he =
      Proj.awayι W (r * s) (SetLike.mul_mem_graded hr hs)
        (he.trans_le (Nat.le_add_right e n)) :=
    Proj.SpecMap_awayMap_awayι W hr he hs rfl
  rw [← hf, ← Category.assoc, ← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom (a.comp f)) ≫ Proj.awayι W r hr he = _
  rw [h]

private theorem point_sameDegree (v : ι → S) {t : MvPolynomial ι R} {e n : ℕ}
    (h : e = n) (a : t ∈ W e) (b : t ∈ W n) (he : 0 < e) (hn : 0 < n)
    (u : IsUnit (aeval v t)) :
    actualWeightedProjectiveChartPoint d v u a he =
      actualWeightedProjectiveChartPoint d v u b hn := by
  subst n
  rfl

/-- The original common projective point can be computed on either affine
chart when both denominator evaluations are units. -/
theorem actualWeightedProjectiveChartPoint_overlap (v : ι → S)
    {r s : MvPolynomial ι R} {e n : ℕ} (hr : r ∈ W e) (hs : s ∈ W n)
    (he : 0 < e) (hn : 0 < n) (ru : IsUnit (aeval v r)) (su : IsUnit (aeval v s)) :
    actualWeightedProjectiveChartPoint d v ru hr he =
      actualWeightedProjectiveChartPoint d v su hs hn := by
  have hu : IsUnit (aeval v (r * s)) := by rw [map_mul]; exact ru.mul su
  have h₁ := point_product d v hr hs he (t := r * s) rfl ru hu
  have h₂ := point_product d v hs hr hn (mul_comm r s) su hu
  exact h₁.symm.trans ((point_sameDegree d v (Nat.add_comm e n) _ _ _ _ hu).trans h₂)

end WP.AlgebraicGeometry.MarkedCurves
