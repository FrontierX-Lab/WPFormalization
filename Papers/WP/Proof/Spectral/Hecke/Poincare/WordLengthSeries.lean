import Papers.WP.Proof.Spectral.Hecke.Poincare.ConeWordSize
import Mathlib.Analysis.PSeries

/-! Nonnegative series indexed by finite Hecke words, grouped by the
actual number of nonzero digits. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace WP.V5.Spectral.HeckePoincareProof

abbrev WordOfLength (n : ℕ) := {xs : List HeckeDigit // xs.length = n}

def wordAppendEquiv (m n : ℕ) : WordOfLength m × WordOfLength n ≃ WordOfLength (m+n) where
  toFun p := ⟨p.1.val ++ p.2.val,by rw [List.length_append,p.1.property,p.2.property]⟩
  invFun x := ⟨⟨x.val.take m,List.length_take_of_le (by rw [x.property]; omega)⟩,
    ⟨x.val.drop m,by rw [List.length_drop,x.property]; omega⟩⟩
  left_inv := by
    rintro ⟨x,y⟩
    apply Prod.ext <;> apply Subtype.ext
    · exact List.take_left' x.property
    · exact List.drop_left' x.property
  right_inv := by
    intro x
    exact Subtype.ext (List.take_append_drop _ _)

private def wordConsEquiv (n : ℕ) : HeckeDigit × WordOfLength n ≃ WordOfLength (n+1) where
  toFun p := ⟨p.1::p.2.val,by rw [List.length_cons,p.2.property]⟩
  invFun xs := by
    rcases xs with ⟨xs,h⟩
    cases xs with
    | nil => simp at h
    | cons d ds => exact ⟨d,⟨ds,Nat.succ.inj h⟩⟩
  left_inv := by rintro ⟨d,ds,h⟩; rfl
  right_inv := by
    rintro ⟨xs,h⟩
    cases xs with
    | nil => simp at h
    | cons d ds => rfl

theorem nonnegative_summable_product {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hf : Summable f) (hg : Summable g) (hf₀ : ∀ x,0 ≤ f x) (hg₀ : ∀ y,0 ≤ g y) :
    Summable (fun p : α × β => f p.1 * g p.2) := by
  refine (summable_prod_of_nonneg (fun p => mul_nonneg (hf₀ p.1) (hg₀ p.2))).2
    ⟨fun x => hg.mul_left (f x),?_⟩
  simp only [tsum_mul_left]
  exact hf.mul_right _

theorem tsum_nonnegative_product {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hf : Summable f) (hg : Summable g) (hf₀ : ∀ x,0 ≤ f x) (hg₀ : ∀ y,0 ≤ g y) :
    (∑' p : α × β, f p.1 * g p.2) = (∑' x, f x) * (∑' y, g y) := by
  rw [(nonnegative_summable_product hf hg hf₀ hg₀).tsum_prod]
  simp only [tsum_mul_left,tsum_mul_right]

def wordProduct (f : HeckeDigit → ℝ) (xs : List HeckeDigit) : ℝ :=
  (xs.map f).prod

theorem wordProduct_nonneg {f : HeckeDigit → ℝ} (hf : ∀ d,0 ≤ f d) (xs : List HeckeDigit) :
    0 ≤ wordProduct f xs := by
  exact List.prod_nonneg (fun x h => by obtain ⟨d,_,rfl⟩ := List.mem_map.mp h; exact hf d)

theorem wordByLength_summable_iff {f : List HeckeDigit → ℝ} (hf : ∀ ds,0 ≤ f ds) :
    Summable f ↔ (∀ n : ℕ, Summable (fun ds : WordOfLength n => f ds.val)) ∧
      Summable (fun n : ℕ => ∑' ds : WordOfLength n, f ds.val) := by
  rw [← (Equiv.sigmaFiberEquiv (List.length : List HeckeDigit → ℕ)).summable_iff]
  exact summable_sigma_of_nonneg (fun p => hf p.2.val)

theorem wordProduct_length {f : HeckeDigit → ℝ} (hf : Summable f) (hf₀ : ∀ d, 0 ≤ f d) (n : ℕ) :
    Summable (fun ds : WordOfLength n => wordProduct f ds.val) ∧
      (∑' ds : WordOfLength n, wordProduct f ds.val) = (∑' d, f d)^n := by
  induction n with
  | zero =>
    let : Unique (WordOfLength 0) := {
      default := ⟨[],rfl⟩
      uniq := fun ds => Subtype.ext (List.length_eq_zero_iff.mp ds.property) }
    have hn : (default : WordOfLength 0).val = [] := rfl
    exact ⟨Summable.of_finite,by simp [wordProduct,hn]⟩
  | succ n ih =>
    have hSumm := nonnegative_summable_product hf ih.1 hf₀
      (fun ds => wordProduct_nonneg hf₀ ds.val)
    have hT := tsum_nonnegative_product hf ih.1 hf₀ (fun ds => wordProduct_nonneg hf₀ ds.val)
    rw [← (wordConsEquiv n).summable_iff]
    refine ⟨hSumm,?_⟩
    rw [← (wordConsEquiv n).tsum_eq]
    change (∑' p : HeckeDigit × WordOfLength n, f p.1 * wordProduct f p.2.val) = _
    rw [hT,ih.2,pow_succ']

theorem wordProduct_summable_iff {f : HeckeDigit → ℝ} (hf : Summable f) (hf₀ : ∀ d,0 ≤ f d) :
    Summable (wordProduct f) ↔ (∑' d, f d) < 1 := by
  rw [wordByLength_summable_iff (wordProduct_nonneg hf₀)]
  have h := wordProduct_length hf hf₀
  simp only [(h _).1,forall_const,true_and]
  simp_rw [(h _).2]
  rw [summable_geometric_iff_norm_lt_one,Real.norm_of_nonneg (tsum_nonneg hf₀)]

def scaledDigitWeight (t s : ℝ) (d : HeckeDigit) : ℝ := (t * digitMagnitude d)^(-2*s)

theorem scaledDigitWeight_pos {t : ℝ} (ht : 0 < t) (s : ℝ) (d : HeckeDigit) :
    0 < scaledDigitWeight t s d :=
  Real.rpow_pos_of_pos (mul_pos ht (zero_lt_one.trans_le (one_le_digitMagnitude d))) _

theorem scaledDigitWeight_eq (t s : ℝ) (ht : 0 < t) (d : HeckeDigit) :
    scaledDigitWeight t s d = t^(-2*s) * ((d.2:ℝ)+1)^(-2*s) := by
  rw [scaledDigitWeight,Real.mul_rpow ht.le (zero_le_one.trans (one_le_digitMagnitude d)),digitMagnitude]

theorem nat_digit_pseries_iff (s : ℝ) :
    Summable (fun n : ℕ => ((n:ℝ)+1)^(-2*s)) ↔ 1/2 < s := by
  have h := summable_nat_add_iff (f := fun n : ℕ => (n : ℝ)^(-2*s)) 1
  simp only [Nat.cast_add,Nat.cast_one,Real.summable_nat_rpow] at h
  rw [h]
  constructor <;> intro hs <;> linarith

theorem scaledDigitWeight_summable {t s : ℝ} (ht : 0 < t) (hs : 1/2 < s) :
    Summable (scaledDigitWeight t s) := by
  rw [show scaledDigitWeight t s = fun d : HeckeDigit =>
      t^(-2*s) * ((d.2:ℝ)+1)^(-2*s) from funext (scaledDigitWeight_eq t s ht)]
  refine (summable_prod_of_nonneg (fun p : Bool × ℕ => ?_)).2 ⟨?_,?_⟩
  · exact mul_nonneg (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg (by positivity) _)
  · intro b
    exact ((nat_digit_pseries_iff s).2 hs).mul_left _
  · exact Summable.of_finite

theorem scaledDigitWeight_tsum {t s : ℝ} (ht : 0 < t) (hs : 1/2 < s) :
    (∑' d : HeckeDigit, scaledDigitWeight t s d) =
      2 * (t^(-2*s) * (∑' n : ℕ, ((n:ℝ)+1)^(-2*s))) := by
  rw [(scaledDigitWeight_summable ht hs).tsum_prod]
  simp only [scaledDigitWeight_eq t s ht,tsum_mul_left,tsum_fintype,Finset.sum_const,Finset.card_univ,
    Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat]

theorem digitSizeProduct_rpow {t : ℝ} (ht : 0 < t) (s : ℝ) (xs : List HeckeDigit) :
    (digitSizeProduct t xs)^(-2*s) = wordProduct (scaledDigitWeight t s) xs := by
  induction xs with
  | nil => simp [digitSizeProduct,wordProduct]
  | cons d xs ih =>
    change ((t * digitMagnitude d) * digitSizeProduct t xs)^(-2*s) = _
    rw [Real.mul_rpow (mul_nonneg ht.le (zero_le_one.trans (one_le_digitMagnitude d)))
      (digitSizeProduct_pos ht xs).le]
    change scaledDigitWeight t s d * (digitSizeProduct t xs)^(-2*s) = _
    rw [ih]
    rfl

#print axioms wordProduct_summable_iff
#print axioms scaledDigitWeight_tsum

end WP.V5.Spectral.HeckePoincareProof
