import Papers.WP.Proof.V5.ShortCurves.Proofs.PositiveGenus.Complete
import Papers.WP.Proof.RandomGeometry.GeneralPlanarStarPrefactor
import Papers.WP.Proof.Tight.V5CoefficientIdentities

/-! Literal FS3 saddle and parameter prefactor. This module preserves the
vanishing high-density r factor rather than replacing it by a constant. -/

noncomputable section
namespace WP.V5.Stage1.ShortFS3
open Set

/-- Exactly the source FS3 prefactor, without its inessential absolute constant. -/
def sourcePrefactor (g n : ℕ) : ℝ :=
  let x := RandomGeometry.primitiveSaddleX g n
  let Y := inverseY x
  (n : ℝ) * a Y * r Y^2 / (x * (g : ℝ)^2)

lemma source_saddle_spec (g n : ℕ) (hg : 2 ≤ g) (hn : 2 ≤ n) :
    RandomGeometry.primitiveSaddleX g n ∈ Ioo (0 : ℝ) xCritical ∧
      (complexity g 1 : ℝ)*Psi (RandomGeometry.primitiveSaddleX g n) =
        ((n-1 : ℕ) : ℝ) := by
  have he : RandomGeometry.primitiveSaddleX g n =
      BoundaryConvolution.boundarySaddle g 1 (n-1) := by
    unfold RandomGeometry.primitiveSaddleX BoundaryConvolution.boundarySaddle
    rw [RandomGeometry.primitive_complexity g (by omega)]
  rw [he]
  exact ⟨(BoundaryConvolution.boundarySaddle_spec g 1 (n-1) hg (by omega)).1,
    (BoundaryConvolution.boundarySaddle_spec g 1 (n-1) hg (by omega)).2.1⟩

lemma sourcePrefactor_pos (g n : ℕ) (hg : 2 ≤ g) (hn : 2 ≤ n) :
    0 < sourcePrefactor g n := by
  have hx := (source_saddle_spec g n hg hn).1
  have hY := (inverseY_branch _ ⟨hx.1.le,hx.2⟩).1
  have hgR : 0 < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  exact div_pos (mul_pos (mul_pos hnR (a_pos _ hY)) (sq_pos_of_pos (r_pos _ hY)))
    (mul_pos hx.1 (sq_pos_of_pos hgR))

lemma sourcePrefactor_identity (g n : ℕ) (hg : 2 ≤ g) (hn : 2 ≤ n) :
    sourcePrefactor g n =
      ((n : ℝ) / ((n-1 : ℕ) : ℝ)) *
        ((complexity g 1 : ℝ) / (g : ℝ)^2) *
        (r (inverseY (RandomGeometry.primitiveSaddleX g n)) /
          A (inverseY (RandomGeometry.primitiveSaddleX g n))) := by
  let x := RandomGeometry.primitiveSaddleX g n
  let Y := inverseY x
  have hs := source_saddle_spec g n hg hn
  have hY := (inverseY_branch x ⟨hs.1.1.le,hs.1.2⟩).1
  have hxy := (inverseY_branch x ⟨hs.1.1.le,hs.1.2⟩).2
  have hk := Psi_XR_eq_kernel_ratio Y hY
  rw [hxy] at hk
  have hh : 0 < (complexity g 1 : ℝ) := by
    exact_mod_cast (show 0 < complexity g 1 by unfold complexity; omega)
  have hm : 0 < ((n-1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n-1 by omega)
  have ha := (a_pos Y hY).ne'
  have hr := (r_pos Y hY).ne'
  have hA := (Analysis.marked_A_pos Y ⟨hY.1,hY.2.le⟩).ne'
  have hmean : ((n-1 : ℕ) : ℝ)*(A Y*a Y*r Y) = (complexity g 1 : ℝ)*x := by
    rw [hk] at hs
    exact (eq_div_iff (mul_ne_zero (mul_ne_zero hA ha) hr)).mp
      (by simpa only [mul_div_assoc] using hs.2.symm)
  have hxeq : x = (((n-1 : ℕ) : ℝ)*(A Y*a Y*r Y))/(complexity g 1 : ℝ) :=
    (eq_div_iff hh.ne').mpr (by nlinarith only [hmean])
  change (n : ℝ)*a Y*r Y^2/(x*(g : ℝ)^2) =
    ((n : ℝ)/((n-1 : ℕ) : ℝ))*((complexity g 1 : ℝ)/(g : ℝ)^2)*(r Y/A Y)
  rw [hxeq]
  field_simp

lemma sourcePrefactor_uniform_upper :
    ∃ K : ℝ, 0 < K ∧ ∀ g n : ℕ, 2 ≤ g → 2 ≤ n →
      sourcePrefactor g n ≤ K / (g : ℝ) := by
  obtain ⟨a₀,ha₀,hA⟩ := singleMarking_A_uniform_lower
  refine ⟨2*Real.pi^2/a₀,by positivity,?_⟩
  intro g n hg hn
  have hx := (source_saddle_spec g n hg hn).1
  have hY := (inverseY_branch _ ⟨hx.1.le,hx.2⟩).1
  have hgR : 0 < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
  have hm : 0 < ((n-1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n-1 by omega)
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnm : ((n-1 : ℕ) : ℝ) = (n : ℝ)-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hnfrac : (n : ℝ) / ((n-1 : ℕ) : ℝ) ≤ 2 := by
    apply (div_le_iff₀ hm).mpr
    rw [hnm]
    linarith
  have hh : (complexity g 1 : ℝ) / (g : ℝ)^2 ≤ 2/(g : ℝ) := by
    rw [RandomGeometry.primitive_complexity g (by omega)]
    apply (div_le_iff₀ (sq_pos_of_pos hgR)).mpr
    field_simp
    linarith
  have hr : r (inverseY (RandomGeometry.primitiveSaddleX g n)) ≤ Real.pi^2/2 := by
    have hb := Analysis.r_le_pi _ hY
    linarith [hY.1]
  have hratio : r (inverseY (RandomGeometry.primitiveSaddleX g n)) /
      A (inverseY (RandomGeometry.primitiveSaddleX g n)) ≤ (Real.pi^2/2)/a₀ :=
    div_le_div₀ (by positivity) hr ha₀ (hA _ ⟨hY.1,hY.2.le⟩)
  rw [sourcePrefactor_identity g n hg hn]
  have hlo := (r_pos _ hY).le
  have hAn := (Analysis.marked_A_pos _ ⟨hY.1,hY.2.le⟩).le
  calc
    _ ≤ 2 * (2/(g : ℝ)) * ((Real.pi^2/2)/a₀) :=
      mul_le_mul (mul_le_mul hnfrac hh (by positivity) (by norm_num))
        hratio (div_nonneg hlo hAn) (by positivity)
    _ = _ := by field_simp

end WP.V5.Stage1.ShortFS3
