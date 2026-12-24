import Papers.WP.Proof.Spectral.Huang.LeadingVolume.ShiftedScalarCommonExpansion

/-! The full actual scalar ratio satisfies the original local linear cusp
threshold in the literal inverse genus scale. -/

noncomputable section
universe u v
namespace WP.V5.Spectral.LeadingPantsVolumeProof
open WP WP.External WP.HigherOrder PowerSeries Finset

/-- The same exact scalar factors in literal inverse genus. -/
def physicalShiftedScalarGenusSeries (P : PsiTheory) (n H p δ : ℕ) : Series :=
  PowerSeries.rescale (((n+2*H+2:ℕ):ℝ)/2) (physicalShiftedScalarCommonGenusSeries P n H p δ)

theorem actual_shifted_scalar_genus_series_expansion {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P) :
    ∃ c : ℕ, 2 ≤ c ∧ ∀ n H p δ : ℕ, 1 ≤ p → p+δ = n+2*H →
      ∀ J g : ℕ,
        let L := J+H+δ+1
        let R := ((c*L:ℕ):ℝ)^c * ((n:ℝ)+1)
        R ≤ (g:ℝ) →
        ScalarFiniteExpansionAt
          ((8*Real.pi^2)^δ*(g:ℝ)^δ * (cuspVolume G (g-H) p / cuspVolume G g n))
          (physicalShiftedScalarGenusSeries P n H p δ) (g:ℝ) R (J+1) := by
  obtain ⟨D, hD, hAt⟩ := actual_shifted_scalar_common_genus_series_expansion G
  obtain ⟨c, hc⟩ := exists_nat_gt (4*D+4)
  have hc3R : (3:ℝ) ≤ c := by linarith
  have hc3 : 3 ≤ c := by exact_mod_cast hc3R
  refine ⟨c, by omega, ?_⟩
  intro n H p δ hp hD₁
  let F := physicalShiftedScalarCommonGenusSeries P n H p δ
  have hf := hAt n H p δ hp hD₁
  let s := n+2*H+2
  let a : ℝ := (s:ℝ)/2
  intro J g
  dsimp only
  intro hg
  let L := J+H+δ+1
  let R := ((c*L:ℕ):ℝ)^c * ((n:ℝ)+1)
  let U := D*((H:ℝ)+2*δ+1)*(((J+1:ℕ):ℝ)+1)
  let h : ℝ := 2*(g:ℝ)/(s:ℝ)
  change R ≤ (g:ℝ) at hg
  have hL : 1 ≤ L := by unfold L; omega
  have hLr : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hs : (0:ℝ) < s := by unfold s; positivity
  have ha : 0 < a := by unfold a; positivity
  have hu : 0 ≤ U := by unfold U; positivity
  have hN : 1 ≤ (n:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hA : a ≤ (L:ℝ)*((n:ℝ)+1) := by
    have hHL : (H:ℝ)+1 ≤ L := by exact_mod_cast (show H+1 ≤ L by unfold L; omega)
    unfold a s
    push_cast
    nlinarith only [hHL,hLr,mul_nonneg (show 0 ≤ (L:ℝ)-1 by linarith)
      (Nat.cast_nonneg (α := ℝ) n),Nat.cast_nonneg (α := ℝ) n]
  have hM : (H:ℝ)+2*δ+1 ≤ 2*(L:ℝ) := by
    exact_mod_cast (show H+2*δ+1 ≤ 2*L by unfold L; omega)
  have hJ : (((J+1:ℕ):ℝ)+1) ≤ 2*(L:ℝ) := by
    exact_mod_cast (show J+1+1 ≤ 2*L by unfold L; omega)
  have hU : U ≤ 4*D*(L:ℝ)^2 := by
    unfold U
    have hm := mul_le_mul hM hJ (by positivity) (by positivity)
    convert mul_le_mul_of_nonneg_left hm (show 0 ≤ D by linarith) using 1 <;> ring
  have hR : a*U ≤ R := by
    calc
      _ ≤ ((L:ℝ)*((n:ℝ)+1)) * (4*D*(L:ℝ)^2) :=
        mul_le_mul hA hU hu (by positivity)
      _ = (4*D) * (L:ℝ)^3 * ((n:ℝ)+1) := by ring
      _ ≤ ((c*L:ℕ):ℝ)^c * ((n:ℝ)+1) := by
        push_cast
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hcL : 1 ≤ (c:ℝ)*(L:ℝ) := by nlinarith
        have hcn : (c:ℝ) ≤ (c:ℝ)^3 := by
          simpa only [pow_one] using pow_le_pow_right₀ (show (1:ℝ) ≤ c by linarith)
            (show 1 ≤ (3:ℕ) by omega)
        calc
          _ ≤ (c:ℝ)^3 * (L:ℝ)^3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = ((c:ℝ)*(L:ℝ))^3 := by rw [mul_pow]
          _ ≤ _ := pow_le_pow_right₀ hcL hc3
  have haH : a*h=(g:ℝ) := by
    unfold a h
    field_simp [hs.ne']
  have hAt : U ≤ h := by
    have he : h = (g:ℝ)/a := (eq_div_iff ha.ne').mpr (by
      simpa only [mul_comm h a] using haH)
    rw [he]
    apply (le_div_iff₀ ha).mpr
    simpa only [mul_comm U a] using hR.trans hg
  have hg0 : 0 < (g:ℝ) := by
    have hpos : 0 < R := by unfold R; positivity
    exact hpos.trans_le hg
  have hh0 : 0 < h := by unfold h; positivity
  have hb := hf (J+1) g (by omega) hAt
  constructor
  · intro j hj
    rw [physicalShiftedScalarGenusSeries, PowerSeries.coeff_rescale, abs_mul, abs_of_nonneg (pow_nonneg ha.le _)]
    refine (mul_le_mul_of_nonneg_left (hb.1 j hj) (pow_nonneg ha.le _)).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hR _
  · intro k hk hkJ
    have htr : truncationValue (PowerSeries.rescale a F) k (1/(g:ℝ)) =
        truncationValue F k (1/h) := by
      unfold truncationValue
      apply sum_congr rfl
      intro j _
      rw [PowerSeries.coeff_rescale]
      have he : a * (1/(g:ℝ)) = 1/h := by
        rw [← haH]
        field_simp [ha.ne', hh0.ne']
      calc
        _ = PowerSeries.coeff j F * (a*(1/(g:ℝ)))^j := by rw [mul_pow]; ring
        _ = _ := by rw [he]
    change |(8*Real.pi^2)^δ*(g:ℝ)^δ * (cuspVolume G (g-H) p / cuspVolume G g n) -
      truncationValue (PowerSeries.rescale a F) k (1/(g:ℝ))| ≤ _
    rw [htr]
    refine (hb.2 k hk hkJ).trans ?_
    apply pow_le_pow_left₀ (by positivity)
    have he : U/h=(a*U)/(g:ℝ) := by rw [← haH]; field_simp [ha.ne',hh0.ne']
    rw [he]
    exact div_le_div_of_nonneg_right hR hg0.le

theorem actual_shifted_scalar_expansion {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P) :
    ∃ c : ℕ, 2 ≤ c ∧ ∀ n H p δ : ℕ, 1 ≤ p → p+δ = n+2*H →
      ∃ F : Series, ∀ J g : ℕ,
        let L := J+H+δ+1
        let R := ((c*L:ℕ):ℝ)^c * ((n:ℝ)+1)
        R ≤ (g:ℝ) →
        ScalarFiniteExpansionAt
          ((8*Real.pi^2)^δ*(g:ℝ)^δ * (cuspVolume G (g-H) p / cuspVolume G g n))
          F (g:ℝ) R (J+1) := by
  obtain ⟨c,hc,h⟩ := actual_shifted_scalar_genus_series_expansion G
  refine ⟨c,hc,?_⟩
  intro n H p δ hp hDim
  exact ⟨physicalShiftedScalarGenusSeries P n H p δ,h n H p δ hp hDim⟩

end WP.V5.Spectral.LeadingPantsVolumeProof
