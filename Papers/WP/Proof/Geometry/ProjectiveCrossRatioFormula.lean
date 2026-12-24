import Papers.WP.Proof.Geometry.ProjectiveQuadruple

noncomputable section
namespace WP.Geometry.ProjectiveQuadruple

open Matrix OnePoint
variable {K : Type*} [Field K] [DecidableEq K]

/-- The normalization convention agrees with this usual affine cross-ratio
formula when all four marked points are finite. -/
theorem crossRatioValue_of_finite (p : Configuration K) (a b c d : K)
    (ha : p 0 = (a : OnePoint K)) (hb : p 1 = (b : OnePoint K))
    (hc : p 2 = (c : OnePoint K)) (hd : p 3 = (d : OnePoint K)) :
    crossRatioValue p = ((d - b) * (c - a)) / ((d - a) * (c - b)) := by
  have hdistinct (i j : Fin 4) (x y : K)
      (hi : p i = (x : OnePoint K)) (hj : p j = (y : OnePoint K)) (hij : i ≠ j) :
      x ≠ y := by
    intro h
    apply hij
    apply p.injective
    rw [hi, hj, h]
  have hca : c - a ≠ 0 := sub_ne_zero.mpr (hdistinct 2 0 c a hc ha (by decide))
  have hcb : c - b ≠ 0 := sub_ne_zero.mpr (hdistinct 2 1 c b hc hb (by decide))
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (hdistinct 1 0 b a hb ha (by decide))
  have hda : d - a ≠ 0 := sub_ne_zero.mpr (hdistinct 3 0 d a hd ha (by decide))
  let M : Matrix (Fin 2) (Fin 2) K := !![c - a, -b * (c - a); c - b, -a * (c - b)]
  have hdet : M.det ≠ 0 := by
    have he : M.det = (c - a) * (c - b) * (b - a) := by
      rw [Matrix.det_fin_two]
      change (c - a) * (-a * (c - b)) - (-b * (c - a)) * (c - b) = _
      ring
    rw [he]
    exact mul_ne_zero (mul_ne_zero hca hcb) hba
  let g : GL (Fin 2) K := GeneralLinearGroup.mkOfDetNeZero M hdet
  have hga : g • (a : OnePoint K) = ∞ := by
    simp [OnePoint.smul_some_eq_ite, g, M, mul_comm]
  have hgb : g • (b : OnePoint K) = ((0 : K) : OnePoint K) := by
    have hden : (c - b) * b + -a * (c - b) ≠ 0 := by
      convert mul_ne_zero hcb hba using 1
      ring
    rw [OnePoint.smul_some_eq_ite]
    change (if (c - b) * b + -a * (c - b) = 0 then ∞ else
      ((((c - a) * b + -b * (c - a)) / ((c - b) * b + -a * (c - b)) : K) : OnePoint K)) = _
    rw [ite_eq_right hden]
    simp [mul_comm]
  have hgc : g • (c : OnePoint K) = ((1 : K) : OnePoint K) := by
    have hden : (c - b) * c + -a * (c - b) ≠ 0 := by
      convert mul_ne_zero hcb hca using 1
      ring
    have he : (c - a) * c + -b * (c - a) = (c - b) * c + -a * (c - b) := by ring
    rw [OnePoint.smul_some_eq_ite]
    change (if (c - b) * c + -a * (c - b) = 0 then ∞ else
      ((((c - a) * c + -b * (c - a)) / ((c - b) * c + -a * (c - b)) : K) : OnePoint K)) = _
    rw [ite_eq_right hden, he, div_self hden]
  have hnorm : ProjGenLinGroup.mk g • firstTriple p = ProjectiveTriple.standard K := by
    ext i
    fin_cases i
    · change g • p 0 = ∞
      rw [ha]
      exact hga
    · change g • p 1 = ((0 : K) : OnePoint K)
      rw [hb]
      exact hgb
    · change g • p 2 = ((1 : K) : OnePoint K)
      rw [hc]
      exact hgc
  have hng : normalizer p = ProjGenLinGroup.mk g :=
    ProjectiveTriple.normalizing_pgl_unique (firstTriple p) (normalizer_spec p) hnorm
  apply OnePoint.coe_injective
  rw [coe_crossRatioValue]
  change normalizer p • p 3 = _
  rw [hng, ProjectiveTriple.pgl_mk_smul, hd]
  have hden : (c - b) * d + -a * (c - b) ≠ 0 := by
    convert mul_ne_zero hcb hda using 1
    ring
  rw [OnePoint.smul_some_eq_ite]
  change (if (c - b) * d + -a * (c - b) = 0 then ∞ else
    ((((c - a) * d + -b * (c - a)) / ((c - b) * d + -a * (c - b)) : K) : OnePoint K)) = _
  rw [ite_eq_right hden]
  congr 1
  congr 1 <;> ring


end WP.Geometry.ProjectiveQuadruple
