import Papers.WP.Proof.Spectral.Scalar.SublinearFactorialTail
import Papers.WP.Proof.Spectral.Scalar.SublinearFactorialRatio

/-! Reindexing the Appendix S genus sectors and evaluating their saddle powers. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Stage1.CriticalMovingNumerics

open Finset WP.V5.Task2.CriticalMoving

universe u

/-- A sector of distinct exterior compositions is bounded by the whole
nonnegative sum in (S.8). The coordinates h_i-1 use only the stable
topological indices, so the cut is at the outside topological deficit. -/
theorem factorial_sector_le_ambient {ι : Type u} (s : Finset ι) (w K q : ℕ)
    (z : ι → Fin w → ℕ) (hsum : ∀ i ∈ s, ∑ j, z i j = K)
    (hsector : ∀ i ∈ s, q ≤ K - univ.sup (z i))
    (hinj : Set.InjOn z (s : Set ι)) :
    (∑ i ∈ s, ∏ j, ((z i j).factorial : ℝ)) ≤ factorialOutsideMaximum w K q := by
  classical
  let pack (i : s) (j : Fin w) : Fin (K + 1) :=
    ⟨z i j, Nat.lt_succ_of_le (by
      rw [← hsum i i.property]
      exact single_le_sum (f := z i) (fun _ _ => Nat.zero_le _) (mem_univ j))⟩
  have hp : Function.Injective pack := by
    intro i j hij
    apply Subtype.ext
    apply hinj i.property j.property
    funext k
    exact congrArg Fin.val (congrFun hij k)
  let weight (v : Fin w → Fin (K + 1)) : ℝ :=
    if (∑ j, (v j).val) = K ∧ q ≤ K - univ.sup (fun j => (v j).val) then
      ∏ j, ((v j).val.factorial : ℝ) else 0
  have hweight (i : s) : weight (pack i) = ∏ j, ((z i j).factorial : ℝ) := by
    change (if (∑ j, z i j) = K ∧ q ≤ K - univ.sup (z i) then
      ∏ j, ((z i j).factorial : ℝ) else 0) = _
    rw [ite_eq_left ⟨hsum i i.property, hsector i i.property⟩]
  calc
    _ = ∑ i ∈ s.attach, ∏ j, ((z i j).factorial : ℝ) :=
      (sum_attach s (fun i : ι => ∏ j, ((z i j).factorial : ℝ))).symm
    _ = ∑ i ∈ s.attach, weight (pack i) := sum_congr rfl (fun i _ => (hweight i).symm)
    _ = ∑ v ∈ s.attach.image pack, weight v := (sum_image (fun _ _ _ _ h => hp h)).symm
    _ ≤ ∑ v, weight v := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => by
      dsimp [weight]
      split_ifs
      · exact prod_nonneg fun _ _ => by positivity
      · exact le_rfl
    _ = _ := rfl

/-- (S.8) and (S.9) on one sector of the original genus sum. Choosing (q=0)
uses the full convolution. Choosing (q=j) also bounds the fixed-(j)
sector, which is the sector tilted in (S.11). -/
theorem sublinear_normalized_factorial_sector_bounds :
    ∃ C : ℝ, 3 ≤ C ∧
    ∀ {ι : Type u} (s : Finset ι) (g n r m b w B K Δ q : ℕ)
      (_hr : 1 ≤ r) (_hm : 1 ≤ m) (_hw : 1 ≤ w) (_hwb : w ≤ b) (_hbm : b ≤ m + 2)
      (_hdeficit : Δ + B = m + b) (_hK : K + Δ = 2 * g - 2)
      (_hgenus : 4 * (n + (r + m) ^ 2) ≤ g) (_hq : q ≤ r + m)
      (z : ι → Fin w → ℕ) (_ : ∀ i ∈ s, ∑ j, z i j = K)
      (_ : ∀ i ∈ s, q ≤ K - univ.sup (z i)) (_ : Set.InjOn z (s : Set ι)),
      ((∑ i ∈ s, ∏ j, ((z i j).factorial : ℝ)) / ((2 * g - 2).factorial : ℝ)) ≤
        C ^ w * w * (q.factorial : ℝ) * (g : ℝ) ^ (-(Δ : ℤ) - (q : ℤ)) := by
  obtain ⟨hfull, C₀, hC₀, htail⟩ := sublinear_factorial_tail_proved
  let C := max 3 C₀
  refine ⟨C, le_max_left _ _, ?_⟩
  intro ι s g n r m b w B K Δ q hr hm hw hwb hbm hdeficit hK hgenus hq z hsum hsector hinj
  obtain ⟨hKw, hK4, hratio⟩ :=
    sublinear_factorial_ratio_source g n r m b w B K Δ hr hm hw hwb hbm hdeficit hK hgenus
  have hwR : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hC : 1 ≤ C := (by norm_num : (1 : ℝ) ≤ 3).trans (le_max_left _ _)
  have hnum := factorial_sector_le_ambient s w K q z hsum hsector hinj
  have hambient : factorialOutsideMaximum w K q ≤
      C ^ w * w * (q.factorial : ℝ) * ((K - q).factorial : ℝ) := by
    by_cases hq0 : q = 0
    · subst q
      simp only [factorialOutsideMaximum, zero_le, and_true, Nat.factorial_zero,
        Nat.cast_one, mul_one, Nat.sub_zero]
      have hnorm : (3 : ℝ) ^ (w - 1) ≤ C ^ w := calc
        _ ≤ C ^ (w - 1) := pow_le_pow_left₀ (by norm_num) (le_max_left _ _) _
        _ ≤ C ^ w := pow_le_pow_right₀ hC (Nat.sub_le _ _)
      change factorialConvolution w K ≤ _
      refine (hfull w K hw).trans ?_
      calc
        _ ≤ C ^ w * (K.factorial : ℝ) := mul_le_mul_of_nonneg_right hnorm (by positivity)
        _ ≤ C ^ w * w * (K.factorial : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hwR (by positivity : 0 ≤ C ^ w)
    · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
      have hqK : q ≤ K / 4 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
      exact (htail w K q hw hq1 hqK (hq.trans hKw)).trans
        (by gcongr; exact le_max_right _ _)
  calc
    _ ≤ (C ^ w * w * (q.factorial : ℝ) * ((K - q).factorial : ℝ)) /
        ((2 * g - 2).factorial : ℝ) :=
      div_le_div_of_nonneg_right (hnum.trans hambient) (by positivity)
    _ = C ^ w * w * (q.factorial : ℝ) *
        (((K - q).factorial : ℝ) / ((2 * g - 2).factorial : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hratio q hq) (by positivity)

end WP.V5.Stage1.CriticalMovingNumerics
