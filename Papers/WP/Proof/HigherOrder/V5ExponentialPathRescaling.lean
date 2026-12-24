import Papers.WP.Proof.HigherOrder.V5ExponentialPathSupBounds
import Papers.WP.Proof.HigherOrder.V5GevreyPathWeights

noncomputable section
namespace WP.HigherOrder.V5
open Set WP.V5.Task2.HigherOrder WP.V5.Task2.HigherOrder.Remaining WP.V5.Task2.HigherOrder.Remaining2

lemma path_child_admissible_parameter (gap a : ℝ) (j k : ℕ) (_hgap : 0 < gap)
    (ha : a ∈ Ioc (0:ℝ) gap) (hk : 0 < k) (hkj : k < j) :
    a*(k:ℝ)/j ∈ Ioc (0:ℝ) gap := by
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  have hjR : (0:ℝ) < j := by exact_mod_cast (show 0<j by omega)
  have hkjR : (k:ℝ) ≤ j := by exact_mod_cast hkj.le
  refine ⟨div_pos (mul_pos ha.1 hkR) hjR,?_⟩
  have he : a*(k:ℝ)/j ≤ a := (div_le_iff₀ hjR).2 (by nlinarith [mul_le_mul_of_nonneg_left hkjR ha.1.le])
  exact he.trans ha.2

lemma path_child_scale_identity (M p j k : ℕ) (a : ℝ) (ha : 0 < a) (hk : 0 < k)
    (hkj : k < j) :
    pathWeight M p k (a*(k:ℝ)/j) = (p:ℝ)+(M:ℝ)*j/a := by
  have hk0 : (k:ℝ) ≠ 0 := by exact_mod_cast (show k≠0 by omega)
  have hj0 : (j:ℝ) ≠ 0 := by exact_mod_cast (show j≠0 by omega)
  unfold pathWeight
  field_simp

lemma profile_bound_by_rescaled_path_sup (P : PsiTheory) (σ0 σ1 : ℝ)
    (hσ0 : 0 < σ0) (hσ01 : σ0 < σ1) (hσρ : σ1 < Real.log kernelReferenceRadius)
    (M j k : ℕ) (hM : 2 ≤ M) (hkj : k < j) (a : ℝ) (ha : a ∈ Ioc (0:ℝ) (σ1-σ0))
    (d : List ℕ) (hd : 1 ≤ d.length) (z : ℂ) (hz : z ∈ kernelReferenceDomain) :
    ‖ComplexCanonical.profileCoefficient P kernelReferenceRoot z d k‖ ≤
      ((d.length:ℝ)+(M:ℝ)*j/a)^k*Real.exp ((σ0+a*(k:ℝ)/j)*d.sum)*
        (rawPathCoefficientSup P kernelReferenceDomain σ0 σ1 M k .profile).toReal := by
  by_cases hk : k = 0
  · subst k
    simp only [ComplexCanonical.profileCoefficient_zero,norm_one,pow_zero,Nat.cast_zero,mul_zero,
      zero_div,add_zero,one_mul,raw_path_sup_zero P σ0 σ1 hσ0 hσ01 M .profile,
      ENNReal.toReal_one,mul_one]
    exact Real.one_le_exp (mul_nonneg hσ0.le (Nat.cast_nonneg _))
  · have hkpos : 0 < k := by omega
    have hadm := path_child_admissible_parameter (σ1-σ0) a j k (sub_pos.mpr hσ01) ha hkpos hkj
    have hb := profile_bound_by_raw_path_sup P σ0 σ1 hσ0 hσ01 hσρ M k hM _ hadm d hd z hz
    rw [path_child_scale_identity M d.length j k a ha.1 hkpos hkj] at hb
    exact hb

lemma cusp_bound_by_rescaled_path_sup (P : PsiTheory) (σ0 σ1 : ℝ)
    (hσ0 : 0 < σ0) (hσ01 : σ0 < σ1) (hσρ : σ1 < Real.log kernelReferenceRadius)
    (M p j i : ℕ) (hM : 2 ≤ M) (hp : 1 ≤ p) (hij : i < j)
    (a : ℝ) (ha : a ∈ Ioc (0:ℝ) (σ1-σ0))
    (z : ℂ) (hz : z ∈ kernelReferenceDomain) :
    ‖ComplexCanonical.cuspCoefficient P kernelReferenceRoot z p i‖ ≤
      ((p:ℝ)+(M:ℝ)*j/a)^i*(rawPathCoefficientSup P kernelReferenceDomain σ0 σ1 M i .cusp).toReal := by
  by_cases hi : i=0
  · subst i
    simp only [ComplexCanonical.cuspCoefficient_zero,norm_one,pow_zero,
      raw_path_sup_zero P σ0 σ1 hσ0 hσ01 M .cusp,ENNReal.toReal_one,mul_one,le_refl]
  · have hipos : 0 < i := by omega
    have hadm := path_child_admissible_parameter (σ1-σ0) a j i (sub_pos.mpr hσ01) ha hipos hij
    have hb := cusp_bound_by_raw_path_sup P σ0 σ1 hσ0 hσ01 hσρ M p i hM hp _ hadm z hz
    rw [path_child_scale_identity M p j i a ha.1 hipos hij] at hb
    exact hb

lemma genus_bound_by_rescaled_path_sup (P : PsiTheory) (σ0 σ1 : ℝ)
    (hσ0 : 0 < σ0) (hσ01 : σ0 < σ1) (hσρ : σ1 < Real.log kernelReferenceRadius)
    (M p j i : ℕ) (hM : 2 ≤ M) (hp : 1 ≤ p) (hij : i < j)
    (a : ℝ) (ha : a ∈ Ioc (0:ℝ) (σ1-σ0))
    (z : ℂ) (hz : z ∈ kernelReferenceDomain) :
    ‖ComplexCanonical.genusCoefficient P kernelReferenceRoot z p i‖ ≤
      ((p:ℝ)+(M:ℝ)*j/a)^i*max
        (rawPathCoefficientSup P kernelReferenceDomain σ0 σ1 M i .genus).toReal
        (rawPathCoefficientSup P kernelReferenceDomain σ0 σ1 M i .descent).toReal := by
  by_cases hi : i=0
  · subst i
    simp only [ComplexCanonical.genusCoefficient_zero,norm_one,pow_zero,
      raw_path_sup_zero P σ0 σ1 hσ0 hσ01 M .genus,
      raw_path_sup_zero P σ0 σ1 hσ0 hσ01 M .descent,ENNReal.toReal_one,max_self,mul_one,le_refl]
  · have hipos : 0 < i := by omega
    have hadm := path_child_admissible_parameter (σ1-σ0) a j i (sub_pos.mpr hσ01) ha hipos hij
    have hb := genus_bound_by_raw_path_sup P σ0 σ1 hσ0 hσ01 hσρ M p i hM hp _ hadm z hz
    rw [path_child_scale_identity M p j i a ha.1 hipos hij] at hb
    exact hb

end WP.HigherOrder.V5
