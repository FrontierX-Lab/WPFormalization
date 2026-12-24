import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OriginalN1CutoffMean
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
/-! Finite supported-point counting for the planar resistance estimate.
Truncate the occupancy of every cell at s. A cell with at least 2s points
outside each one of its finer cells consumes at least s units of occupancy.
The bounded overlap of levels then gives the logarithmic factor. -/

noncomputable section
set_option autoImplicit false
open Finset

namespace WP.V5.Spectral.PlanarCutoffs

namespace SupportedPoints

variable {V I : Type*} [DecidableEq I]

private def mass (F : Finset V) (p : V → I) (s : ℕ) : ℕ :=
  ∑ i ∈ F.image p, min s (F.filter (fun v => p v = i)).card

private theorem mass_le (F : Finset V) (p : V → I) (s : ℕ) : mass F p s ≤ F.card := by
  unfold mass
  exact (sum_le_sum (fun i _ => min_le_right s ((F.filter (fun v => p v = i)).card))).trans_eq
    (card_eq_sum_card_fiberwise (f := p) (s := F) (t := F.image p)
      (fun _ h => mem_image_of_mem p h)).symm

omit [DecidableEq I] in
private theorem min_sum_le (J : Finset I) (f : I → ℕ) (s : ℕ) :
    min s (∑ i ∈ J, f i) ≤ ∑ i ∈ J, min s (f i) := by
  by_cases h : ∀ i ∈ J, f i ≤ s
  · refine (min_le_right _ _).trans_eq (sum_congr rfl ?_)
    exact fun i hi => (min_eq_right (h i hi)).symm
  push Not at h
  obtain ⟨i, hi, hsi⟩ := h
  exact (min_le_left _ _).trans ((min_eq_left hsi.le).symm.le.trans
    (single_le_sum (f := fun j => min s (f j)) (fun _ _ => Nat.zero_le _) hi))

private theorem min_card_le (F : Finset V) (p : V → I) (s : ℕ) :
    min s F.card ≤ mass F p s := by
  have h := min_sum_le (F.image p) (fun i => (F.filter (fun v => p v = i)).card) s
  rw [← card_eq_sum_card_fiberwise (f := p) (s := F) (t := F.image p)
    (fun _ h => mem_image_of_mem p h)] at h
  exact h

private theorem spread_mass (F : Finset V) (p : V → I) (s : ℕ) (i₀ : I)
    (h : ∀ i : I, 2 * s ≤ (F.filter fun v => p v ≠ i).card) :
    2 * s ≤ mass F p s := by
  let J := F.image p
  let n (i : I) := (F.filter fun v => p v = i).card
  have hsum : F.card = ∑ i ∈ J, n i := card_eq_sum_card_fiberwise
    (f := p) (fun _ h => mem_image_of_mem p h)
  by_cases hsmall : ∀ i ∈ J, n i ≤ s
  · have hmass : mass F p s = F.card :=
      (sum_congr rfl (fun i hi => min_eq_right (hsmall i hi))).trans hsum.symm
    exact ((h i₀).trans (card_filter_le F _)).trans_eq hmass.symm
  push Not at hsmall
  obtain ⟨i, hi, hg⟩ := hsmall
  have hrest : s ≤ ∑ j ∈ J.erase i, n j := by
    have hc : n i + (F.filter fun v => p v ≠ i).card = F.card :=
      card_filter_add_card_filter_not (s := F) (fun v => p v = i)
    rw [hsum, ← J.add_sum_erase n hi] at hc
    have := h i
    omega
  change 2 * s ≤ ∑ j ∈ J, min s (n j)
  rw [← J.add_sum_erase _ hi, min_eq_left hg.le, two_mul]
  exact Nat.add_le_add_left ((min_eq_left hrest).symm.le.trans (min_sum_le _ _ _)) _

private theorem nested_mass (F : Finset V) (p : V → I) (q : I → I) (s : ℕ) :
    (∑ i ∈ F.image (q ∘ p), mass (F.filter fun v => q (p v) = i) p s) = mass F p s := by
  have href (i : I) :
      mass (F.filter fun v => q (p v) = i) p s =
      ∑ j ∈ (F.image p).filter (fun j => q j = i), min s (F.filter (fun v => p v = j)).card := by
    have he : (F.filter (fun v => q (p v) = i)).image p =
        (F.image p).filter (fun j => q j = i) := by
      ext j
      constructor
      · intro hj
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hj
        obtain ⟨h₁, h₂⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨mem_image_of_mem _ h₁, h₂⟩
      · intro hj
        obtain ⟨hp, hq⟩ := mem_filter.mp hj
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
        exact mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, hq⟩, rfl⟩
    unfold mass
    rw [he]
    refine sum_congr rfl ?_
    intro j hj
    have hq := (mem_filter.mp hj).2
    have hf : (F.filter (fun v => q (p v) = i)).filter (fun v => p v = j) =
        F.filter (fun v => p v = j) := by
      ext v
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by rw [h.2, hq]⟩, h.2⟩⟩
    rw [hf]
  simp_rw [href]
  exact sum_fiberwise_of_maps_to (s := F.image p) (t := F.image (q ∘ p)) (g := q)
    (by rintro j hj; obtain ⟨x, hx, rfl⟩ := mem_image.mp hj; exact mem_image_of_mem _ hx) _

private theorem one_level (F A : Finset V) (p : V → I) (q : I → I) (s K : ℕ) (hA : A ⊆ F)
    (hspread : ∀ a ∈ A, ∀ i : I, 2 * s ≤
      (F.filter fun v => q (p v) = q (p a) ∧ p v ≠ i).card)
    (hpack : ∀ i : I, (A.filter fun a => q (p a) = i).card ≤ K) :
    A.card * s + K * mass F (q ∘ p) s ≤ K * mass F p s := by
  let J := F.image (q ∘ p)
  have hc : A.card = ∑ i ∈ J, (A.filter fun a => q (p a) = i).card :=
    card_eq_sum_card_fiberwise (f := q ∘ p) (fun _ h => mem_image_of_mem _ (hA h))
  rw [hc, sum_mul, ← nested_mass F p q s]
  unfold mass
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum ?_
  intro i _
  let B := F.filter fun v => q (p v) = i
  let C := A.filter fun v => q (p v) = i
  change C.card * s + K * min s B.card ≤ K * mass B p s
  by_cases hC : C.Nonempty
  · obtain ⟨a, ha⟩ := hC
    obtain ⟨ha', hi⟩ := mem_filter.mp ha
    have h : 2 * s ≤ mass B p s := by
      apply spread_mass B p s (p a)
      intro j
      have hh := hspread a ha' j
      rw [hi] at hh
      unfold B
      rwa [filter_filter]
    calc
      _ ≤ K * s + K * s := Nat.add_le_add (Nat.mul_le_mul_right _ (hpack i))
          (Nat.mul_le_mul_left _ (min_le_left _ _))
      _ = K * (2 * s) := by rw [two_mul, mul_add]
      _ ≤ _ := Nat.mul_le_mul_left _ h
  rw [not_nonempty_iff_eq_empty.mp hC, card_empty, zero_mul, zero_add]
  exact Nat.mul_le_mul_left _ (min_card_le B p s)

/-- The number of charged vertices in a nested family of grid cells.
A point is charged at a scale when at least 2s points remain in its cell
after the removal of any single cell h levels finer. -/
theorem charged_points (F A : Finset V) (p : ℕ → V → I) (level : V → ℕ)
    (h s K : ℕ) (hA : A ⊆ F)
    (hcoarse : ∀ n, ∃ q : I → I, p (n + h) = q ∘ p n)
    (hspread : ∀ a ∈ A, ∀ i : I, 2 * s ≤
      (F.filter fun v => p (level a + h) v = p (level a + h) a ∧ p (level a) v ≠ i).card)
    (hpack : ∀ n, ∀ i : I, (A.filter fun a => level a = n ∧ p (n + h) a = i).card ≤ K) :
    A.card * s ≤ K * (h * F.card) := by
  let T (n : ℕ) := mass F (p n) s
  let Q (n : ℕ) := K * ∑ i ∈ range h, T (n + i)
  let C (n : ℕ) := (A.filter fun a => level a = n).card
  have step (n : ℕ) : C n * s + K * T (n + h) ≤ K * T n := by
    obtain ⟨q, hq⟩ := hcoarse n
    unfold C T
    rw [hq]
    refine one_level F _ _ q _ _ ((filter_subset _ A).trans hA) ?_ ?_
    · intro a ha i
      obtain ⟨ha₀, rfl⟩ := mem_filter.mp ha
      have hh := hspread a ha₀ i
      rwa [hq] at hh
    intro i
    have hh := hpack n i
    rw [hq] at hh
    rwa [filter_filter]
  have telescoping (n : ℕ) : C n * s + Q (n + 1) ≤ Q n := by
    have hh := sum_range_succ' (fun i => T (n + i)) h
    rw [sum_range_succ] at hh
    simp only [Nat.add_zero] at hh
    have hh' : Q n + K * T (n + h) = Q (n + 1) + K * T n := by
      unfold Q
      rw [← mul_add, ← mul_add, hh]
      congr 2
      exact sum_congr rfl (fun i _ => by rw [show n + (i + 1) = n + 1 + i by omega])
    have hs := step n
    omega
  have hsum (m : ℕ) : (∑ n ∈ range m, C n) * s + Q m ≤ Q 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, add_mul]
      have := telescoping m
      omega
  let m := A.sup level + 1
  have hcard : A.card = ∑ n ∈ range m, C n :=
    card_eq_sum_card_fiberwise (f := level)
      (fun _ ha => mem_range.mpr (Nat.lt_succ_of_le (le_sup ha)))
  rw [hcard]
  refine (Nat.le_add_right _ (Q m)).trans ((hsum m).trans ?_)
  unfold Q
  refine Nat.mul_le_mul_left K ?_
  simpa using sum_le_sum (s := range h) (f := fun i => T (0 + i)) (g := fun _ => F.card)
    (fun _ _ => mass_le F _ s)

end SupportedPoints
end WP.V5.Spectral.PlanarCutoffs

namespace WP.V5.Spectral.PlanarCutoffs.SupportedPoints

private def shift (a : Bool) : ℝ := if a then 1/2 else 0

private def index (a : Bool) (d x : ℝ) := ⌊x / d + shift a⌋

private def corner (a : Bool) (d : ℝ) (i : ℤ) := ((i : ℝ) - shift a) * d

private theorem index_eq (a : Bool) {d : ℝ} (hd : 0 < d) (x : ℝ) (i : ℤ) :
    index a d x = i ↔ corner a d i ≤ x ∧ x < corner a d i + d := by
  rw [index, Int.floor_eq_iff]
  unfold corner
  constructor
  · intro h
    constructor
    · exact (le_div_iff₀ hd).mp (by linarith [h.1])
    · have hh : x / d < (i : ℝ) - shift a + 1 := by linarith [h.2]
      simpa only [add_mul, one_mul] using (div_lt_iff₀ hd).mp hh
  · intro h
    have h₁ := (le_div_iff₀ hd).mpr h.1
    have h₂ : x / d < (i : ℝ) - shift a + 1 :=
      (div_lt_iff₀ hd).mpr (by rw [add_mul, one_mul]; exact h.2)
    constructor <;> linarith

private def parentIndex (a : Bool) (i : ℤ) := (i + if a then 1 else 0) / 3

private theorem index_parent (a : Bool) {d : ℝ} (hd : 0 < d) (x : ℝ) :
    index a (d * 3) x = parentIndex a (index a d x) := by
  let i := index a d x
  let j := parentIndex a i
  have h := (index_eq a hd x i).mp rfl
  have hj : 3 * j ≤ i + (if a then 1 else 0) ∧ i + (if a then 1 else 0) + 1 ≤ 3 * (j + 1) := by
    unfold j parentIndex
    omega
  have h₁ : (3 : ℝ) * j ≤ (i : ℝ) + 2 * shift a := by
    have hh := hj.1
    cases a <;> norm_num [shift] at * <;> exact_mod_cast hh
  have h₂ : (i : ℝ) + 2 * shift a + 1 ≤ 3 * ((j : ℝ) + 1) := by
    have hh := hj.2
    cases a <;> norm_num [shift] at * <;> exact_mod_cast hh
  apply (index_eq a (by positivity : 0 < d * 3) x j).mpr
  unfold corner at h ⊢
  exact ⟨by linarith [mul_le_mul_of_nonneg_right h₁ hd.le, h.1],
    by linarith [mul_le_mul_of_nonneg_right h₂ hd.le, h.2]⟩

private theorem padded_index {d : ℝ} (hd : 0 < d) (x : ℝ) :
    ∃ a : Bool, ∀ y : ℝ, 8 * |y - x| ≤ d → index a d y = index a d x := by
  let i := index false d x
  have h := (index_eq false hd x i).mp rfl
  simp only [corner, shift, Bool.false_eq_true, ↓reduceIte, sub_zero] at h
  have aux : ∀ a : Bool, ∀ j : ℤ, corner a d j + d / 4 ≤ x →
      x ≤ corner a d j + 3 * d / 4 →
      ∀ y : ℝ, 8 * |y - x| ≤ d → index a d y = index a d x := by
    intro a j h₁ h₂ y hy
    have h₃ := le_abs_self (y - x)
    have h₄ := neg_le_abs (y - x)
    exact ((index_eq a hd _ j).mpr ⟨by linarith, by linarith⟩).trans
      ((index_eq a hd _ j).mpr ⟨by linarith, by linarith⟩).symm
  by_cases hl : x < (i : ℝ) * d + d / 4
  · refine ⟨true, aux true i ?_ ?_⟩ <;> simp only [corner, shift, ↓reduceIte] <;> linarith [h.1]
  by_cases hr : (i : ℝ) * d + 3 * d / 4 < x
  · refine ⟨true, aux true (i + 1) ?_ ?_⟩ <;>
      simp only [corner, shift, ↓reduceIte, Int.cast_add, Int.cast_one] <;> linarith [h.2]
  refine ⟨false, aux false i ?_ ?_⟩ <;> simp [corner, shift] <;> linarith

private def tile (a : Bool × Bool) (d : ℝ) (z : ℂ) : ℤ × ℤ :=
  (index a.1 d z.re, index a.2 d z.im)

private def parent (a : Bool × Bool) (i : ℤ × ℤ) : ℤ × ℤ :=
  (parentIndex a.1 i.1, parentIndex a.2 i.2)

private def width (b : ℝ) (n : ℕ) := b * 3 ^ n

private theorem tile_refines (a : Bool × Bool) {b : ℝ} (hb : 0 < b) (n h : ℕ) (z : ℂ) :
    tile a (width b (n + h)) z = (parent a)^[h] (tile a (width b n) z) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Function.iterate_succ_apply', ← ih, Nat.add_succ]
    have hw : width b (n + h + 1) = width b (n + h) * 3 := by
      unfold width
      rw [pow_succ, mul_assoc]
    have hd : 0 < width b (n + h) := by unfold width; positivity
    rw [hw]
    exact Prod.ext (index_parent _ hd _) (index_parent _ hd _)

end WP.V5.Spectral.PlanarCutoffs.SupportedPoints

namespace WP.V5.Spectral.PlanarCutoffs.SupportedPoints

private theorem tile_pad {d : ℝ} (hd : 0 < d) (x : ℂ) :
    ∃ a : Bool × Bool, ∀ y : ℂ, 8 * dist y x ≤ d → tile a d y = tile a d x := by
  obtain ⟨u, hu⟩ := padded_index hd x.re
  obtain ⟨v, hv⟩ := padded_index hd x.im
  refine ⟨(u, v), fun y hy => Prod.ext (hu _ ?_) (hv _ ?_)⟩
  · rw [dist_eq_norm] at hy
    have h := Complex.abs_re_le_norm (y - x)
    rw [Complex.sub_re] at h
    linarith
  · rw [dist_eq_norm] at hy
    have h := Complex.abs_im_le_norm (y - x)
    rw [Complex.sub_im] at h
    linarith

private def base (a : Bool × Bool) (d : ℝ) (i : ℤ × ℤ) : ℂ :=
  ⟨corner a.1 d i.1, corner a.2 d i.2⟩

private theorem tile_coords {a : Bool × Bool} {d : ℝ} (hd : 0 < d)
    {i : ℤ × ℤ} {x : ℂ} (hx : tile a d x = i) :
    let z := base a d i
    (z.re ≤ x.re ∧ x.re < z.re + d) ∧ z.im ≤ x.im ∧ x.im < z.im + d :=
  ⟨(index_eq a.1 hd _ _).mp (congrArg Prod.fst hx),
    (index_eq a.2 hd _ _).mp (congrArg Prod.snd hx)⟩

private theorem tile_dist {a : Bool × Bool} {d : ℝ} (hd : 0 < d)
    {i : ℤ × ℤ} {x : ℂ} (hx : tile a d x = i) :
    dist x (base a d i) < 2 * d := by
  obtain ⟨h₁, h₂⟩ := tile_coords hd hx
  rw [dist_eq_norm]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans_lt
  rw [Complex.sub_re, Complex.sub_im, abs_of_nonneg (sub_nonneg.mpr h₁.1),
    abs_of_nonneg (sub_nonneg.mpr h₂.1)]
  linarith [h₁.2, h₂.2]

private def slot (D : ℝ) (k : ℕ) (x₀ x : ℝ) := ⌊(x - x₀) / (D / k)⌋₊

private theorem slot_lt {D : ℝ} {k : ℕ} (hD : 0 < D) (hk : 0 < k) {x₀ x : ℝ}
    (h : x₀ ≤ x ∧ x < x₀ + D) : slot D k x₀ x < k := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  unfold slot
  rw [Nat.floor_lt (div_nonneg (sub_nonneg.mpr h.1) (by positivity)),
    div_lt_iff₀ (by positivity : 0 < D / k), mul_div_cancel₀ _ hk'.ne']
  linarith [h.2]

private theorem same_slot {D : ℝ} {k : ℕ} (hD : 0 < D) (hk : 0 < k) {x₀ x y : ℝ}
    (hx : x₀ ≤ x) (hy : x₀ ≤ y) (hxy : slot D k x₀ x = slot D k x₀ y) : |x - y| < D / k := by
  let δ := D / k
  let n := slot D k x₀ y
  have hδ : 0 < δ := by unfold δ; positivity
  have h (z : ℝ) (hz : x₀ ≤ z) (he : slot D k x₀ z = n) :
      n * δ ≤ z - x₀ ∧ z - x₀ < (n + 1 : ℝ) * δ := by
    have h' := (Nat.floor_eq_iff (div_nonneg (sub_nonneg.mpr hz) hδ.le)).mp he
    exact ⟨(le_div_iff₀ hδ).mp h'.1, (div_lt_iff₀ hδ).mp h'.2⟩
  obtain ⟨hxl, hxu⟩ := h x hx hxy
  obtain ⟨hyl, hyu⟩ := h y hy rfl
  change |x - y| < δ
  rw [abs_lt]
  constructor <;> linarith

private theorem count_tile {V : Type*} (F : Finset V) (z : V → ℂ)
    {a : Bool × Bool} {D : ℝ} {i : ℤ × ℤ} {k : ℕ} (hD : 0 < D) (hk : 0 < k)
    (ht : ∀ x ∈ F, tile a D (z x) = i)
    (hsep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → 2 * (D / k) ≤ dist (z x) (z y)) :
    F.card ≤ k ^ 2 := by
  let b := base a D i
  let f (x : V) := (slot D k b.re (z x).re, slot D k b.im (z x).im)
  have hmap : ∀ x ∈ F, f x ∈ range k ×ˢ range k := by
    intro x hx
    obtain ⟨hx₁, hx₂⟩ := tile_coords hD (ht x hx)
    exact mem_product.mpr ⟨mem_range.mpr (slot_lt hD hk hx₁), mem_range.mpr (slot_lt hD hk hx₂)⟩
  refine (card_le_card_of_injOn f hmap ?_).trans_eq (by simp [sq])
  intro x hx y hy he
  by_contra hxy
  have hbound := hsep x hx y hy hxy
  obtain ⟨hx₁, hx₂⟩ := tile_coords hD (ht x hx)
  obtain ⟨hy₁, hy₂⟩ := tile_coords hD (ht y hy)
  have h₁ := same_slot hD hk hx₁.1 hy₁.1 (congrArg Prod.fst he)
  have h₂ := same_slot hD hk hx₂.1 hy₂.1 (congrArg Prod.snd he)
  have h := Complex.norm_le_abs_re_add_abs_im (z x - z y)
  rw [Complex.sub_re, Complex.sub_im] at h
  rw [dist_eq_norm] at hbound
  linarith

end WP.V5.Spectral.PlanarCutoffs.SupportedPoints

namespace WP.V5.Spectral.PlanarCutoffs.SupportedPoints

variable {V : Type*}

/-- A supported point has at least 2s neighbors in the outer disk,
even after deleting a smaller disk about any point of the plane. -/
def Supported (F : Finset V) (z : V → ℂ) (ρ : V → ℝ) (k s : ℕ) (x : V) : Prop :=
  ∀ w : ℂ, 2 * s ≤ (F.filter fun y =>
    dist (z y) (z x) ≤ 3 ^ k * ρ x ∧ ρ x < 3 ^ k * dist (z y) w).card

private theorem count_one_grid (F A : Finset V) (hA : A ⊆ F)
    (z : V → ℂ) (ρ : V → ℝ) (k s : ℕ) (hs : ∀ x ∈ A, Supported F z ρ k s x)
    (hsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ρ x ≤ dist (z x) (z y))
    (a : Bool × Bool) (b : ℝ) (hb : 0 < b) (l : V → ℕ)
    (hscale : ∀ x ∈ A, width b (l x + (2 * k + 4)) ≤ 24 * 3 ^ k * ρ x)
    (hgrid : ∀ x ∈ A, ∀ y : ℂ, dist y (z x) ≤ 3 ^ k * ρ x →
      tile a (width b (l x + (2 * k + 4))) y = tile a (width b (l x + (2 * k + 4))) (z x)) :
    A.card * s ≤ (48 * 3 ^ k) ^ 2 * ((2 * k + 4) * F.card) := by
  let h := 2 * k + 4
  let p (n : ℕ) (x : V) := tile a (width b n) (z x)
  refine charged_points F A p l h s _ hA (fun n => ⟨(parent a)^[h],
    funext fun x => tile_refines a hb n h (z x)⟩) ?_ ?_
  · intro x hx i
    have hd : 0 < width b (l x) := by unfold width; positivity
    have hcap : 3 ^ k * (2 * width b (l x)) ≤ ρ x := by
      have h₁ : width b (l x + (2 * k + 4)) = width b (l x) * (81 * (3 ^ k : ℝ) ^ 2) := by
        unfold width
        rw [pow_add, pow_add, mul_comm 2 k, pow_mul]
        ring
      have h₂ := hscale x hx
      rw [h₁] at h₂
      apply le_of_mul_le_mul_left _ (show 0 < (3 : ℝ) ^ k by positivity)
      nlinarith only [h₂, mul_nonneg hd.le (sq_nonneg ((3 : ℝ) ^ k))]
    apply (hs x hx (base a (width b (l x)) i)).trans
    apply card_le_card
    intro y hy
    obtain ⟨hyF, h₁, h₂⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨hyF, hgrid x hx _ h₁, ?_⟩
    intro he
    have hu := tile_dist (x := z y) (i := i) (a := a) hd he
    exact h₂.not_ge ((mul_le_mul_of_nonneg_left hu.le (by positivity)).trans hcap)
  intro n i
  let C := A.filter fun x => l x = n ∧ p (n + h) x = i
  have hD : 0 < width b (n + h) := by unfold width; positivity
  refine count_tile C z hD (by positivity) (a := a) (i := i)
    (fun _ hx => (mem_filter.mp hx).2.2) ?_
  intro x hx y hy hxy
  obtain ⟨hxA, hl, _⟩ := mem_filter.mp hx
  apply le_trans _ (hsep x hxA y (mem_filter.mp hy).1 hxy)
  have h₁ := hscale x hxA
  rw [hl] at h₁
  push_cast
  rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < (48 : ℝ) * 3 ^ k)]
  unfold h
  linarith

private theorem scales (F : Finset V) (ρ : V → ℝ) (k : ℕ) (hp : ∀ x ∈ F, 0 < ρ x)
    (hF : F.Nonempty) :
    ∃ (b : ℝ) (l : V → ℕ), 0 < b ∧ ∀ x ∈ F,
      8 * (3 ^ k * ρ x) ≤ width b (l x + (2 * k + 4)) ∧
      width b (l x + (2 * k + 4)) ≤ 24 * 3 ^ k * ρ x := by
  obtain ⟨u, hu, hmin⟩ := F.exists_min_image ρ hF
  let h := 2 * k + 4
  let b := 24 * 3 ^ k * ρ u / 3 ^ h
  have hu' := hp _ hu
  have hw : 0 < b := by unfold b; positivity
  have hn (x : V) (hx : x ∈ F) : ∃ n : ℕ,
      8 * (3 ^ k * ρ x) ≤ width b (n + h) ∧ width b (n + h) ≤ 24 * 3 ^ k * ρ x := by
    obtain ⟨n, hl, hr⟩ := exists_nat_pow_near ((one_le_div hu').mpr (hmin x hx))
      (show (1 : ℝ) < 3 by norm_num)
    rw [le_div_iff₀ hu'] at hl
    rw [div_lt_iff₀ hu', pow_succ] at hr
    have he : width b (n + h) = 24 * 3 ^ k * (3 ^ n * ρ u) := by
      unfold width b
      rw [pow_add]
      field_simp
      ring
    refine ⟨n, ?_⟩
    rw [he]
    constructor
    · linarith only [mul_lt_mul_of_pos_left hr (show 0 < (3 : ℝ) ^ k by positivity)]
    exact mul_le_mul_of_nonneg_left hl (by positivity)
  choose! l hl using hn
  exact ⟨b, l, hw, hl⟩

/-- Supported-point bound for finite planar sets at the triadic scale.
The constants are explicit and independent of the point configuration,
the number of scales, and the ratios between local isolation radii. -/
theorem supported_points_count (F A : Finset V) (hA : A ⊆ F)
    (z : V → ℂ) (ρ : V → ℝ) (k s : ℕ) (hp : ∀ x ∈ F, 0 < ρ x)
    (hsep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → ρ x ≤ dist (z x) (z y))
    (hs : ∀ x ∈ A, Supported F z ρ k s x) :
    A.card * s ≤ 4 * ((48 * 3 ^ k) ^ 2 * ((2 * k + 4) * F.card)) := by
  rcases F.eq_empty_or_nonempty with he | hF
  · have h : A = ∅ := by simpa only [he, Finset.subset_empty] using hA
    simp [h]
  obtain ⟨b, l, hb, hscale⟩ := scales F ρ k hp hF
  have hgrid (x : V) := tile_pad
    (show 0 < width b (l x + (2 * k + 4)) by unfold width; positivity) (z x)
  choose a ha using hgrid
  have hc : A.card = ∑ i : Bool × Bool, (A.filter fun x => a x = i).card :=
    card_eq_sum_card_fiberwise (f := a) (fun _ _ => mem_univ _)
  rw [hc, sum_mul]
  let K := (48 * 3 ^ k) ^ 2 * ((2 * k + 4) * F.card)
  have hpart (i : Bool × Bool) : (A.filter fun x => a x = i).card * s ≤ K := by
    let B := A.filter fun x => a x = i
    have hB : B ⊆ F := (filter_subset _ A).trans hA
    refine count_one_grid F B hB z ρ k s (fun x hx => hs x (mem_filter.mp hx).1)
      (fun x hx y hy => hsep x (hB hx) y (hB hy)) i b hb l
      (fun x hx => (hscale x (hB hx)).2) ?_
    intro x hx y hy
    rw [← (mem_filter.mp hx).2]
    exact ha x y ((mul_le_mul_of_nonneg_left hy (by norm_num)).trans (hscale x (hB hx)).1)
  refine (sum_le_sum (s := univ) (fun i _ => hpart i)).trans_eq ?_
  simp [K, Fintype.card_prod]

end WP.V5.Spectral.PlanarCutoffs.SupportedPoints

end

noncomputable section
set_option autoImplicit false
open Finset

namespace WP.V5.Spectral.PlanarCutoffs.SupportedPoints
open Metric MeasureTheory
open SimpleGraph (mem_edgeFinset)
open scoped ENNReal

variable {V : Type*}

private theorem separated_disk_sum (A : Finset V) (z : V → ℂ) (ρ : V → ℝ)
    (hp : ∀ v, 0 < ρ v)
    (hs : ∀ x y, x ≠ y → ρ x ≤ dist (z x) (z y))
    (w : ℂ) {L : ℝ} (hl : 0 < L) (hw : ∀ x, ρ x ≤ dist (z x) w + L)
    (ha : ∀ x ∈ A, dist (z x) w ≤ 2 * L) :
    ∑ x ∈ A, ρ x ^ 2 ≤ 64 * L ^ 2 := by
  let B (x : V) := ball (z x) (ρ x / 2)
  have hd : (A : Set V).PairwiseDisjoint B := by
    intro x _ y _ hxy
    refine Set.disjoint_left.mpr ?_
    intro q hx hy
    have h := hs y x (Ne.symm hxy)
    rw [dist_comm] at h
    linarith [dist_triangle_left (z x) (z y) q, mem_ball.mp hx, mem_ball.mp hy, hs x y hxy]
  have hsub : (⋃ x ∈ A, B x) ⊆ ball w (4 * L) := by
    intro q hq
    obtain ⟨x, hq⟩ := Set.mem_iUnion.mp hq
    obtain ⟨hx, hq⟩ := Set.mem_iUnion.mp hq
    exact mem_ball.mpr (by linarith [dist_triangle q (z x) w, mem_ball.mp hq, ha x hx, hw x])
  have hvol (x : ℂ) {r : ℝ} (hr : 0 < r) :
      volume (ball x r) = ENNReal.ofReal (r ^ 2 * Real.pi) := by
    rw [Complex.volume_ball, ← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_coe_nnreal,
      NNReal.coe_real_pi, ENNReal.ofReal_mul (by positivity : 0 ≤ r ^ 2)]
  have h : volume (⋃ x ∈ A, B x) ≤ volume (ball w (4 * L)) := measure_mono hsub
  rw [measure_biUnion_finset hd (fun _ _ => isOpen_ball.measurableSet),
    hvol _ (by positivity : 0 < 4 * L)] at h
  have hv (x : V) : volume (B x) = ENNReal.ofReal ((ρ x / 2) ^ 2 * Real.pi) :=
    hvol _ (half_pos (hp x))
  simp_rw [hv] at h
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  simp_rw [div_pow] at h
  rw [← sum_mul, ← sum_div] at h
  have hh := le_of_mul_le_mul_right h Real.pi_pos
  linarith

variable [Fintype V]

open _root_.Classical in
private theorem graph_energy_by_charges (G : SimpleGraph V) (f cost : V → ℝ)
    (hc : ∀ x, 0 ≤ cost x) (d : ℕ) (hd : ∀ x, G.degree x ≤ d)
    (hcharge : ∀ x y, G.Adj x y → (f x - f y) ^ 2 ≤ cost x ∨ (f x - f y) ^ 2 ≤ cost y) :
    graphEnergy G f ≤ (d : ℝ) * ∑ x, cost x := by
  classical
  let C (e : Sym2 V) (x : V) := if x ∈ e then cost x else 0
  have hn (e : Sym2 V) (x : V) : 0 ≤ C e x := by
    unfold C
    split <;> simp [hc]
  have he (e : Sym2 V) (he : e ∈ G.edgeFinset) : edgeEnergy f e ≤ ∑ x, C e x := by
    induction e using Sym2.inductionOn with
    | _ x y =>
      have hxy := (G.mem_edgeSet).mp (mem_edgeFinset.mp he)
      rw [edgeEnergy_mk]
      rcases hcharge x y hxy with hx | hy
      · exact hx.trans ((show cost x = C s(x, y) x by simp [C]).le.trans
          (single_le_sum (fun i _ => hn s(x, y) i) (mem_univ x)))
      · exact hy.trans ((show cost y = C s(x, y) y by simp [C]).le.trans
          (single_le_sum (fun i _ => hn s(x, y) i) (mem_univ y)))
  refine (sum_le_sum he).trans ?_
  rw [sum_comm, mul_sum]
  refine sum_le_sum ?_
  intro x _
  unfold C
  rw [← sum_filter, ← G.incidenceFinset_eq_filter, sum_const, nsmul_eq_mul,
    G.card_incidenceFinset_eq_degree]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd x) (hc x)

private def cap (t : ℝ) := max (1 - max (t - 1) 0) 0

private theorem cap_mem (t : ℝ) : 0 ≤ cap t ∧ cap t ≤ 1 :=
  ⟨le_max_right _ _, max_le (sub_le_self _ (le_max_right _ _)) zero_le_one⟩

private theorem cap_eq_one {t : ℝ} (ht : t ≤ 1) : cap t = 1 := by
  simp [cap, max_eq_right (sub_nonpos.mpr ht)]

private theorem cap_eq_zero {t : ℝ} (ht : 2 ≤ t) : cap t = 0 :=
  max_eq_right (sub_nonpos.mpr ((show 1 ≤ t - 1 by linarith).trans (le_max_left _ _)))

private theorem cap_lip (x y : ℝ) : |cap x - cap y| ≤ |x - y| := by
  apply (abs_max_sub_max_le_abs _ _ _).trans
  rw [sub_sub_sub_cancel_left, abs_sub_comm]
  simpa only [sub_sub_sub_cancel_right] using abs_max_sub_max_le_abs (x - 1) (y - 1) 0

private def layer (z : V → ℂ) (w : ℂ) (L : ℝ) (x : V) := cap (dist (z x) w / L)

open _root_.Classical in
private theorem layer_energy (G : SimpleGraph V) (z : V → ℂ) (ρ : V → ℝ)
    (hp : ∀ v, 0 < ρ v)
    (hs : ∀ x y, x ≠ y → ρ x ≤ dist (z x) (z y))
    {K : ℝ} (hK : 0 < K) (hedge : ∀ x y, G.Adj x y → dist (z x) (z y) ≤ K * ρ x)
    {d : ℕ} (hd : ∀ x, G.degree x ≤ d)
    (w : ℂ) {L : ℝ} (hl : 0 < L) (hw : ∀ x, ρ x ≤ dist (z x) w + L) :
    graphEnergy G (layer z w L) ≤ 64 * d * K ^ 2 := by
  let f := layer z w L
  let A := univ.filter fun x => dist (z x) w ≤ 2 * L
  let c (x : V) := if dist (z x) w ≤ 2 * L then (K / L) ^ 2 * ρ x ^ 2 else 0
  have hc (x : V) : 0 ≤ c x := by unfold c; split <;> positivity
  have hlip (x y : V) (h : G.Adj x y) (hx : dist (z x) w ≤ 2 * L) :
      (f x - f y) ^ 2 ≤ c x := by
    have hu : |f x - f y| ≤ K / L * ρ x := by
      refine (cap_lip _ _).trans ?_
      rw [← sub_div, abs_div, abs_of_pos hl, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right ((abs_dist_sub_le _ _ _).trans (hedge _ _ h)) hl.le
    have h' := (sq_le_sq₀ (abs_nonneg _) (by positivity [hp x] : 0 ≤ K / L * ρ x)).mpr hu
    unfold c
    rw [ite_eq_left hx]
    rwa [sq_abs, mul_pow] at h'
  have hout (x : V) (hx : ¬ dist (z x) w ≤ 2 * L) : f x = 0 :=
    cap_eq_zero ((le_div_iff₀ hl).mpr (le_of_not_ge hx))
  have hcharge (x y : V) (h : G.Adj x y) : (f x - f y) ^ 2 ≤ c x ∨ (f x - f y) ^ 2 ≤ c y := by
    by_cases hx : dist (z x) w ≤ 2 * L
    · exact Or.inl (hlip x y h hx)
    by_cases hy : dist (z y) w ≤ 2 * L
    · exact Or.inr (by rw [sub_sq_comm]; exact hlip y x h.symm hy)
    exact Or.inl (by rw [hout x hx, hout y hy]; simpa using hc x)
  refine (graph_energy_by_charges G f c hc d hd hcharge).trans ?_
  unfold c
  rw [← sum_filter, ← mul_sum]
  have hm := separated_disk_sum A z ρ hp hs w hl hw (fun _ hx => (mem_filter.mp hx).2)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (sq_nonneg _))
    (Nat.cast_nonneg _)).trans_eq ?_
  field_simp

end WP.V5.Spectral.PlanarCutoffs.SupportedPoints

namespace WP.V5.Spectral.PlanarCutoffs.SupportedPoints

open Metric
open SimpleGraph (mem_edgeFinset)
variable {V : Type*} [Fintype V]

private theorem disjoint_differences (f : ℕ → ℝ)
    (h : ∀ i j : ℕ, i < j → f i ≠ 0 → f j = 0) (k : ℕ) :
    (∑ i ∈ range k, f i) ^ 2 = ∑ i ∈ range k, f i ^ 2 := by
  by_cases ha : ∀ i ∈ range k, f i = 0
  · rw [sum_eq_zero ha, sum_eq_zero (fun i hi => by rw [ha i hi, zero_pow (by decide : 2 ≠ 0)])]
    norm_num
  push Not at ha
  obtain ⟨i, hi, hx⟩ := ha
  have he (j : ℕ) (_ : j ∈ range k) (hji : j ≠ i) : f j = 0 := by
    rcases lt_or_gt_of_ne hji with hj | hj
    · by_contra hj'
      exact hx (h _ _ hj hj')
    exact h _ _ hj hx
  rw [sum_eq_single_of_mem i hi he, sum_eq_single_of_mem i hi (fun j hj hji => by
    rw [he j hj hji, zero_pow (by decide : 2 ≠ 0)])]

private theorem averaged_energy (G : SimpleGraph V) (f : ℕ → V → ℝ) {C : ℝ}
    (h : ∀ i j : ℕ, i < j → ∀ x y, G.Adj x y → f i x ≠ f i y → f j x = f j y)
    (hc : ∀ i, graphEnergy G (f i) ≤ C) {k : ℕ} (hk : 0 < k) :
    graphEnergy G (fun x => (∑ i ∈ range k, f i x) / k) ≤ C / k := by
  classical
  let F (x : V) := (∑ i ∈ range k, f i x) / k
  have hsum (e : Sym2 V) (he : e ∈ G.edgeFinset) :
      edgeEnergy F e = (∑ i ∈ range k, edgeEnergy (f i) e) / (k : ℝ) ^ 2 := by
    induction e using Sym2.inductionOn with
    | _ x y =>
      have hxy := (G.mem_edgeSet).mp (mem_edgeFinset.mp he)
      have hl (i j : ℕ) (hij : i < j) (hp : f i x - f i y ≠ 0) : f j x - f j y = 0 :=
        sub_eq_zero.mpr (h i j hij x y hxy (sub_ne_zero.mp hp))
      simp only [edgeEnergy_mk, F, ← sub_div, div_pow, ← sum_sub_distrib,
        disjoint_differences (fun i => f i x - f i y) hl k]
  change graphEnergy G F ≤ _
  rw [graphEnergy, sum_congr rfl hsum, ← sum_div, sum_comm]
  refine (div_le_div_of_nonneg_right (sum_le_sum (s := range k) (fun i _ => hc i))
    (sq_nonneg _)).trans_eq ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  field_simp

open _root_.Classical in
private theorem annulus (G : SimpleGraph V) (z : V → ℂ) (ρ : V → ℝ)
    (hp : ∀ v, 0 < ρ v) (hs : ∀ x y, x ≠ y → ρ x ≤ dist (z x) (z y))
    {K : ℝ} (hK : 0 < K) (hedge : ∀ x y, G.Adj x y → dist (z x) (z y) ≤ K * ρ x)
    {d : ℕ} (hd : ∀ x, G.degree x ≤ d)
    {Q : ℝ} (hQ : 2 + 3 * K ≤ Q) (w : ℂ) {R : ℝ} (hR : 0 < R)
    (hw : ∀ x, ρ x ≤ dist (z x) w + R) {k : ℕ} (hk : 0 < k) :
    ∃ f : V → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
      (∀ x, dist (z x) w ≤ R → f x = 1) ∧ (∀ x, Q ^ k * R ≤ dist (z x) w → f x = 0) ∧
      graphEnergy G f ≤ 64 * d * K ^ 2 / k := by
  have hq : 1 ≤ Q := by linarith
  have hq' : 0 < Q := by linarith
  let L (i : ℕ) := Q ^ i * R
  let f (i : ℕ) := layer z w (L i)
  have hL (i : ℕ) : R ≤ L i := le_mul_of_one_le_left hR.le (one_le_pow₀ hq)
  have hL' (i : ℕ) : 0 < L i := hR.trans_le (hL i)
  have hwide (i j : ℕ) (hij : i < j) : (2 + 3 * K) * L i ≤ L j := by
    refine (mul_le_mul_of_nonneg_right hQ (hL' i).le).trans ?_
    unfold L
    rw [← mul_assoc, ← pow_succ']
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq hij) hR.le
  have h₁ (i : ℕ) (x : V) (h : dist (z x) w ≤ L i) : f i x = 1 :=
    cap_eq_one ((div_le_one (hL' i)).mpr h)
  have h₀ (i : ℕ) (x : V) (h : 2 * L i ≤ dist (z x) w) : f i x = 0 :=
    cap_eq_zero ((le_div_iff₀ (hL' i)).mpr h)
  have hpair (i j : ℕ) (hij : i < j) (x y : V) (he : G.Adj x y)
      (hx : dist (z x) w ≤ 2 * L i) : f j x = f j y := by
    have hρ : ρ x ≤ 3 * L i := by linarith [hw x, hL i]
    have hxy := (hedge x y he).trans (mul_le_mul_of_nonneg_left hρ hK.le)
    have hm := hwide i j hij
    have hs' := mul_pos hK (hL' i)
    apply (h₁ j x (by linarith)).trans
    rw [dist_comm] at hxy
    exact (h₁ j y (by linarith [dist_triangle (z y) (z x) w])).symm
  have hgap (i j : ℕ) (hij : i < j) (x y : V) (he : G.Adj x y) (hn : f i x ≠ f i y) :
      f j x = f j y := by
    by_cases hx : dist (z x) w ≤ 2 * L i
    · exact hpair i j hij x y he hx
    by_cases hy : dist (z y) w ≤ 2 * L i
    · exact (hpair i j hij y x he.symm hy).symm
    exact (hn ((h₀ i x (le_of_not_ge hx)).trans (h₀ i y (le_of_not_ge hy)).symm)).elim
  have hen (i : ℕ) : graphEnergy G (f i) ≤ 64 * d * K ^ 2 :=
    layer_energy G z ρ hp hs hK hedge hd w (hL' i)
      (fun x => (hw x).trans (by gcongr; exact hL i))
  refine ⟨_, ?_, ?_, ?_, averaged_energy G f hgap hen hk⟩
  · intro x
    have hx (i : ℕ) : 0 ≤ f i x ∧ f i x ≤ 1 := cap_mem _
    refine ⟨div_nonneg (sum_nonneg fun i _ => (hx i).1) (by positivity),
      (div_le_one (by positivity : 0 < (k : ℝ))).mpr ?_⟩
    simpa using sum_le_sum (s := range k) (fun i _ => (hx i).2)
  · intro x hx
    rw [sum_congr rfl (fun i _ => h₁ i x (hx.trans (hL i))), sum_const, card_range,
      nsmul_eq_mul, mul_one, div_self (by positivity : (k : ℝ) ≠ 0)]
  intro x hx
  rw [sum_eq_zero, zero_div]
  intro i hi
  exact h₀ i x ((show 2 * L i ≤ (2 + 3 * K) * L i by
    linarith [mul_pos hK (hL' i)]).trans ((hwide i k (mem_range.mp hi)).trans hx))

end WP.V5.Spectral.PlanarCutoffs.SupportedPoints

namespace WP.V5.Spectral.PlanarCutoffs.SupportedPoints

open Metric
open scoped ENNReal
variable {V : Type*} [Fintype V]

private theorem energy_product (G : SimpleGraph V) (f g : V → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    graphEnergy G (fun x => f x * (1 - g x)) ≤ 2 * (graphEnergy G f + graphEnergy G g) := by
  classical
  unfold graphEnergy
  rw [← sum_add_distrib, mul_sum]
  apply sum_le_sum
  intro e _
  induction e using Sym2.inductionOn with
  | _ x y =>
    simp only [edgeEnergy_mk]
    have h₁ : ((f x - f y) * (1 - g x)) ^ 2 ≤ (f x - f y) ^ 2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _)
        (pow_le_one₀ (sub_nonneg.mpr (hg x).2) (sub_le_self _ (hg x).1))
    have h₂ : ((g x - g y) * f y) ^ 2 ≤ (g x - g y) ^ 2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (hf y).1 (hf y).2)
    nlinarith only [h₁, h₂, sq_nonneg ((f x - f y) * (1 - g x) + (g x - g y) * f y)]

open _root_.Classical in
private theorem potential_gives_resistance (G : SimpleGraph V) (x : V) (B : Finset V)
    {r : ℝ} (hr : 0 < r) {f : V → ℝ} (hf : f ∈ dirichletPotentials x B)
    (he : graphEnergy G f * r ≤ 1) :
    ENNReal.ofReal r ≤ effectiveResistance G x B := by
  have hx : x ∈ B := by
    by_contra h
    exact one_ne_zero (hf.2.1.symm.trans (hf.2.2 x h))
  have hbound : BddBelow (graphEnergy G '' dirichletPotentials x B) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨g, _, rfl⟩
    exact graph_energy_nonneg _ _
  have hu : effectiveConductance G x B ≤ graphEnergy G f :=
    csInf_le hbound (Set.mem_image_of_mem _ hf)
  rw [effectiveResistance, ite_eq_left hx, ← inv_inv (ENNReal.ofReal r),
    ENNReal.inv_le_inv, ← ENNReal.ofReal_inv_of_pos hr]
  exact ENNReal.ofReal_le_ofReal (hu.trans (((le_div_iff₀ hr).mpr he).trans_eq (one_div _)))

open _root_.Classical in
private theorem singleton_resistance (G : SimpleGraph V) (x : V)
    {d : ℕ} (hd : ∀ v, G.degree v ≤ d) {r : ℝ} (hr : 0 < r) (hdr : d * r ≤ 1) :
    ENNReal.ofReal r ≤ effectiveResistance G x {x} := by
  let f (v : V) := if v = x then (1 : ℝ) else 0
  have hf : f ∈ dirichletPotentials x {x} := by
    refine ⟨fun v => ?_, by simp [f], fun v hv => ?_⟩
    · unfold f; split <;> simp
    exact ite_eq_right (fun h => hv (mem_singleton.mpr h))
  apply potential_gives_resistance G x _ hr hf
  have hc (v : V) : 0 ≤ f v := (hf.1 v).1
  have hu := graph_energy_by_charges G f f hc d hd (by
    intro v w _
    unfold f
    split <;> split <;> norm_num)
  have htotal : ∑ v, f v = 1 := by simp [f]
  rw [htotal, mul_one] at hu
  exact (mul_le_mul_of_nonneg_right hu hr.le).trans hdr

open _root_.Classical in
/-- A center that is not supported admits a unit-voltage test on at most
2s vertices. The grounded complement is taken in the original graph. -/
theorem unsupported_potential (G : SimpleGraph V) (z : V → ℂ) (ρ : V → ℝ)
    (hp : ∀ v, 0 < ρ v) (hs : ∀ x y, x ≠ y → ρ x ≤ dist (z x) (z y))
    {K : ℝ} (hK : 0 < K) (hedge : ∀ x y, G.Adj x y → dist (z x) (z y) ≤ K * ρ x)
    {d : ℕ} (hd : ∀ x, G.degree x ≤ d)
    {Q : ℝ} (hQ : 2 + 3 * K ≤ Q) (n k s : ℕ) (he : (3 : ℝ) ^ k = Q ^ (n + 2))
    (x : V) (hx : ¬ Supported univ z ρ k s x) :
    ∃ (B : Finset V) (f : V → ℝ), B.card ≤ 2 * s ∧ f ∈ dirichletPotentials x B ∧
      graphEnergy G f ≤ 256 * d * K ^ 2 / (n + 1 : ℝ) := by
  unfold Supported at hx
  push Not at hx
  obtain ⟨w, hw⟩ := hx
  let U := (3 : ℝ) ^ k
  let R := ρ x / U
  let A := univ.filter fun y => dist (z y) (z x) ≤ U * ρ x ∧ ρ x < U * dist (z y) w
  let D := univ.filter fun y => dist (z y) w ≤ R
  have hA : A.card < 2 * s := hw
  have hU : 0 < U := by unfold U; positivity
  have hR : 0 < R := div_pos (hp x) hU
  have hq : 1 ≤ Q := by linarith
  have hQ' : 0 < Q := by linarith
  have hnx : ∀ v, ρ v ≤ dist (z v) (z x) + ρ x := by
    intro v
    by_cases hv : v = x
    · simp [hv]
    exact le_add_of_le_of_nonneg (hs _ _ hv) (hp _).le
  obtain ⟨f, hf, hf₁, hf₀, hE⟩ := annulus G z ρ hp hs hK hedge hd hQ (z x) (hp x) hnx
    (Nat.succ_pos n)
  have hfx := hf₁ x (by simpa only [dist_self] using (hp x).le)
  have hE' : graphEnergy G f ≤ 64 * d * K ^ 2 / (n + 1 : ℝ) := by simpa using hE
  have hlow : Q ^ (n + 1) ≤ U := by
    unfold U
    rw [he]
    exact pow_le_pow_right₀ hq (by omega)
  have hfout (y : V) (hy : y ∉ A) (h' : y ∉ D) : f y = 0 := by
    apply hf₀
    apply (mul_le_mul_of_nonneg_right hlow (hp x).le).trans
    by_contra! h
    have hfar : R < dist (z y) w := lt_of_not_ge fun hdy => h' (mem_filter.mpr ⟨mem_univ _, hdy⟩)
    exact hy (mem_filter.mpr ⟨mem_univ _, h.le, (div_lt_iff₀' hU).mp hfar⟩)
  by_cases hD : D.card ≤ 1
  · refine ⟨A ∪ D, f, (card_union_le _ _).trans (by omega), ⟨hf, hfx, ?_⟩, hE'.trans ?_⟩
    · intro y hy
      exact hfout y (fun h => hy (mem_union_left _ h)) (fun h => hy (mem_union_right _ h))
    exact div_le_div_of_nonneg_right (by nlinarith [show 0 ≤ (d : ℝ) * K ^ 2 by positivity])
      (by positivity)
  obtain ⟨y, hy, v, hv, hyv⟩ := one_lt_card.mp (lt_of_not_ge hD)
  have hr (u : V) : ∃ y ∈ D, u ≠ y := by
    by_cases hu : u = y
    · exact ⟨v, hv, by rwa [hu]⟩
    exact ⟨y, hy, hu⟩
  have hwρ (u : V) : ρ u ≤ dist (z u) w + R := by
    obtain ⟨v, hv, huv⟩ := hr u
    exact (hs u v huv).trans ((dist_triangle_right _ _ _).trans
      (add_le_add le_rfl (mem_filter.mp hv).2))
  obtain ⟨g, hg, hg₁, hg₀, hG⟩ := annulus G z ρ hp hs hK hedge hd hQ w hR hwρ (Nat.succ_pos n)
  have hgx : g x = 0 := by
    apply hg₀
    have hub : Q ^ (n + 1) * R + R ≤ ρ x := by
      have hb : 1 ≤ Q ^ (n + 1) := one_le_pow₀ hq
      have hh : Q ^ (n + 1) + 1 ≤ U := by
        unfold U
        rw [he, pow_succ Q (n + 1)]
        nlinarith [mul_le_mul_of_nonneg_left (show 2 ≤ Q by linarith) (zero_le_one.trans hb)]
      rw [← add_one_mul]
      exact (mul_le_mul_of_nonneg_right hh hR.le).trans_eq (mul_div_cancel₀ _ hU.ne')
    change Q ^ (n + 1) * R ≤ dist (z x) w
    linarith only [hub, hwρ x]
  have hG' : graphEnergy G g ≤ 64 * d * K ^ 2 / (n + 1 : ℝ) := by simpa using hG
  refine ⟨A, fun v => f v * (1 - g v), hA.le, ⟨fun v => ?_, by simp [hfx, hgx], ?_⟩,
    (energy_product G f g hf hg).trans ?_⟩
  · exact ⟨mul_nonneg (hf v).1 (sub_nonneg.mpr (hg v).2),
      (mul_le_of_le_one_right (hf v).1 (sub_le_self _ (hg v).1)).trans (hf v).2⟩
  · intro v hav
    by_cases hv : v ∈ D
    · simp [hg₁ v (mem_filter.mp hv).2]
    simp [hfout v hav hv]
  refine (mul_le_mul_of_nonneg_left (add_le_add hE' hG') (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
  ring

end WP.V5.Spectral.PlanarCutoffs.SupportedPoints

namespace WP.V5.Spectral.PlanarCutoffs.SupportedPoints
open scoped ENNReal

private def countConstant (Q : ℝ) (m : ℕ) :=
  4 * (48 : ℝ) ^ 2 * Q ^ 4 * (4 * m + 4) * ((Real.log (Q ^ 3))⁻¹ + 1)

private theorem support_bound {A N m n k s : ℕ} {u Q : ℝ} (hu : 1 ≤ u)
    (hlog : 1 ≤ Real.log u) (hq : 1 < Q) (hl : (Q ^ 3) ^ n ≤ u)
    (he : (3 : ℝ) ^ k = Q ^ (n + 2)) (hk : k = m * (n + 2))
    (hs : u ≤ s) (h : A * s ≤ 4 * ((48 * 3 ^ k) ^ 2 * ((2 * k + 4) * N))) :
    (A : ℝ) ≤ countConstant Q m * resistanceFailureRate u * N := by
  have hu' : 0 < u := zero_lt_one.trans_le hu
  have hq' : 0 < Q := zero_lt_one.trans hq
  have hQ : 0 < Real.log (Q ^ 3) := Real.log_pos (one_lt_pow₀ hq (by decide))
  have hscale : ((3 : ℝ) ^ k) ^ 2 ≤ Q ^ 4 * (u ^ (-1 / 3 : ℝ) * u) := by
    have h₁ : ((Q ^ 3) ^ n) ^ (2 / 3 : ℝ) ≤ u ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hl (by norm_num)
    have h₂ : (Q ^ 3) ^ n = (Q ^ n) ^ 3 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    rw [h₂, ← Real.rpow_natCast_mul (by positivity : 0 ≤ Q ^ n), show (↑(3 : ℕ) : ℝ) *
      (2 / 3) = (↑(2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h₁
    rw [he, ← Real.rpow_add_one hu'.ne', show (-1 / 3 : ℝ) + 1 = 2 / 3 by norm_num]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ Q ^ 4))
    rw [pow_add]
    exact le_of_eq (by ring)
  have hlevel : (2 * (k : ℝ) + 4) ≤ (4 * m + 4 : ℝ) * ((Real.log (Q ^ 3))⁻¹ + 1) * Real.log u := by
    have h₁ := Real.log_le_log (by positivity : 0 < (Q ^ 3) ^ n) hl
    rw [Real.log_pow] at h₁
    have h₂ : (n : ℝ) ≤ (Real.log (Q ^ 3))⁻¹ * Real.log u := by
      rw [← div_eq_inv_mul, le_div_iff₀ hQ]
      exact h₁
    have h₃ : (n : ℝ) + 1 ≤ ((Real.log (Q ^ 3))⁻¹ + 1) * Real.log u := by linarith
    rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h₃ (by positivity))
    rw [hk]
    push_cast
    nlinarith [show (0 : ℝ) ≤ m * (n : ℝ) by positivity]
  have h' : (A : ℝ) * s ≤ 4 * ((48 * (3 : ℝ) ^ k) ^ 2 * ((2 * (k : ℝ) + 4) * N)) := by
    exact_mod_cast h
  apply le_of_mul_le_mul_right _ hu'
  refine (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg A)).trans (h'.trans ?_)
  rw [mul_pow]
  have hh := mul_le_mul (mul_le_mul_of_nonneg_left hscale (sq_nonneg (48 : ℝ)))
    (mul_le_mul_of_nonneg_right hlevel (Nat.cast_nonneg N)) (by positivity) (by positivity)
  refine (mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 4)).trans_eq ?_
  unfold countConstant resistanceFailureRate
  ring

end WP.V5.Spectral.PlanarCutoffs.SupportedPoints

namespace WP.V5.Spectral.PlanarCutoffs.SupportedPoints

open scoped ENNReal

/-- A finite graph drawn by separated centers, with edges short compared
to the local isolation radii. This hypothesis uses no energy or resistance. -/
def HasSeparatedLayout {V : Type*} (G : SimpleGraph V) (K : ℝ) : Prop :=
  ∃ (z : V → ℂ) (ρ : V → ℝ), (∀ x, 0 < ρ x) ∧
    (∀ x y, x ≠ y → ρ x ≤ dist (z x) (z y)) ∧
    (∀ x y, G.Adj x y → dist (z x) (z y) ≤ K * ρ x)

/-- A disk packing whose adjacent radii have a uniform ratio supplies
the required separated layout by using disk centers and radii directly. -/
theorem layout_of_tangent_disks {V : Type*} {G : SimpleGraph V} {K : ℝ}
    (z : V → ℂ) (ρ : V → ℝ) (hp : ∀ x, 0 < ρ x)
    (hsep : ∀ x y, x ≠ y → ρ x + ρ y ≤ dist (z x) (z y))
    (hedge : ∀ x y, G.Adj x y → dist (z x) (z y) = ρ x + ρ y ∧ ρ y ≤ K * ρ x) :
    HasSeparatedLayout G (1 + K) := by
  refine ⟨z, ρ, hp, (fun x y h => (le_add_of_nonneg_right (hp y).le).trans (hsep x y h)),
    fun x y h => ?_⟩
  obtain ⟨h₁, h₂⟩ := hedge x y h
  rw [h₁, add_mul, one_mul]
  exact add_le_add le_rfl h₂

private theorem compare_energy {C Q u A : ℝ} {n : ℕ} (hC : 0 < C)
    (hu : 1 ≤ u) (hupper : u < (Q ^ 3) ^ (n + 1))
    (hA : 0 ≤ A) (hs : A * Real.log (Q ^ 3) ≤ C) :
    A / (n + 1 : ℝ) * (C⁻¹ * Real.log u) ≤ 1 := by
  have hlog := Real.log_le_log (zero_lt_one.trans_le hu) hupper.le
  rw [Real.log_pow, Nat.cast_succ] at hlog
  have hn : 0 < (n : ℝ) + 1 := by positivity
  calc
    _ ≤ A / (n + 1 : ℝ) * (C⁻¹ * (((n : ℝ) + 1) * Real.log (Q ^ 3))) := by gcongr
    _ = A * Real.log (Q ^ 3) / C := by field_simp
    _ ≤ 1 := (div_le_one hC).mpr hs

set_option maxHeartbeats 1500000 in
-- The same constant governs the energy, set size, and all real support scales.
open _root_.Classical in
/-- Exact failure count, simultaneously for all finite graphs with a
fixed maximum degree and layout constant. The energy and resistance
are those of the original unoriented unit-conductance network. -/
theorem resistance_count_of_layout (d : ℕ) (K : ℝ) (hK : 0 < K) :
    ∃ c : ℝ, 0 < c ∧ ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      HasSeparatedLayout G K → (∀ x, G.degree x ≤ d) → ∀ u : ℝ, 1 ≤ u →
      ((resistanceFailureVertices G c u).card : ℝ≥0∞) ≤
        ENNReal.ofReal (c⁻¹ * resistanceFailureRate u) * (Fintype.card V : ℝ≥0∞) := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (2 + 3 * K) (show (1 : ℝ) < 3 by norm_num)
  let Q := (3 : ℝ) ^ m
  have hQ : 2 + 3 * K ≤ Q := hm.le
  have hq : 1 < Q := by linarith
  let C := max (max 4 (d : ℝ))
    (max ((256 * d * K ^ 2) * Real.log (Q ^ 3)) (countConstant Q m))
  have hC₄ : 4 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hCd : (d : ℝ) ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hCE : 256 * d * K ^ 2 * Real.log (Q ^ 3) ≤ C :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hCM : countConstant Q m ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hC : 0 < C := by linarith
  refine ⟨C⁻¹, inv_pos.mpr hC, ?_⟩
  intro V _ G hdraw hd u hu
  let A := resistanceFailureVertices G C⁻¹ u
  have hlog := Real.log_nonneg hu
  have hu' : 0 < u := zero_lt_one.trans_le hu
  have hrate : 0 ≤ resistanceFailureRate u := by unfold resistanceFailureRate; positivity
  have hgoal (h : (A.card : ℝ) ≤ C * resistanceFailureRate u * Fintype.card V) :
      (A.card : ℝ≥0∞) ≤ ENNReal.ofReal (C⁻¹⁻¹ * resistanceFailureRate u) *
        (Fintype.card V : ℝ≥0∞) := by
    rw [inv_inv, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (mul_nonneg hC.le hrate)]
    exact ENNReal.ofReal_le_ofReal h
  apply hgoal
  by_cases hl : Real.log u ≤ 1
  · have hem : A = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr ?_
      intro x hx
      apply (mem_filter.mp hx).2
      refine ⟨{x}, ?_, ?_⟩
      · rw [card_singleton, Nat.cast_one, inv_inv]
        exact one_le_mul_of_one_le_of_one_le (by linarith) hu
      rcases hlog.eq_or_lt with hh | hh
      · simp [← hh]
      apply singleton_resistance G x hd (mul_pos (inv_pos.mpr hC) hh)
      rw [← mul_assoc]
      have hdC : (d : ℝ) * C⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv]
        exact (div_le_one hC).mpr hCd
      exact (mul_le_mul_of_nonneg_right hdC hlog).trans (by simpa only [one_mul] using hl)
    rw [hem, card_empty, Nat.cast_zero]
    positivity
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near hu (one_lt_pow₀ hq (by decide : 3 ≠ 0))
  let k := m * (n + 2)
  have he : (3 : ℝ) ^ k = Q ^ (n + 2) := pow_mul _ _ _
  let s := ⌈u⌉₊
  obtain ⟨z, ρ, hp, hsep, hedge⟩ := hdraw
  have hall (x : V) (hx : x ∈ A) : Supported univ z ρ k s x := by
    by_contra hs
    obtain ⟨B, f, hB, hf, hE⟩ := unsupported_potential G z ρ hp hsep hK hedge hd hQ n k s he x hs
    apply (mem_filter.mp hx).2
    refine ⟨B, ?_, ?_⟩
    · rw [inv_inv]
      have hb : (B.card : ℝ) ≤ 2 * s := by exact_mod_cast hB
      have hs' : (s : ℝ) < u + 1 := Nat.ceil_lt_add_one hu'.le
      exact (hb.trans (by linarith : 2 * (s : ℝ) ≤ 4 * u)).trans
        (mul_le_mul_of_nonneg_right hC₄ hu'.le)
    have hpot : 0 < C⁻¹ * Real.log u := mul_pos (inv_pos.mpr hC) (by linarith)
    apply potential_gives_resistance G x B hpot hf
    exact (mul_le_mul_of_nonneg_right hE hpot.le).trans
      (compare_energy hC hu hn' (by positivity) hCE)
  have hnum := supported_points_count univ A (subset_univ A) z ρ k s
    (fun x _ => hp x) (fun x _ y _ => hsep x y) hall
  rw [card_univ] at hnum
  exact (support_bound hu (by linarith) hq hn he (rfl : k = m * (n + 2))
    (Nat.le_ceil _) hnum).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCM hrate) (Nat.cast_nonneg _))

end WP.V5.Spectral.PlanarCutoffs.SupportedPoints

namespace WP.V5.CuspOpening
open WP.V5.Spectral.PlanarCutoffs.SupportedPoints

open _root_.Classical in
/-- The full resistance comparison follows from the purely geometric
separated layout property for drawings of finite bounded-degree graphs. -/
theorem planar_resistance_of_separated_layouts
    (h : ∀ d : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      HasPlanarGraphDrawing G → (∀ x, G.degree x ≤ d) → HasSeparatedLayout G K) :
    PlanarResistanceCountComparison := by
  intro d
  obtain ⟨K, hK, hLayout⟩ := h d
  obtain ⟨c, hc, hcount⟩ := resistance_count_of_layout d K hK
  exact ⟨c, hc, fun V _ G hdraw hd => hcount V G (hLayout V G hdraw hd) hd⟩

end WP.V5.CuspOpening
