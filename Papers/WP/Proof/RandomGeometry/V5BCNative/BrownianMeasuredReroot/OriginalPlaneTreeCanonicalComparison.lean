import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeCanonicalLift

/-! Compare the two metrics along one first descent ray. The budget for
rounding long contacts is proportional to the number of disjoint long
intervals. The two cropped ends cost a coarse modulus of continuity. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter MeasureTheory
open scoped unitInterval Topology

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

open LimitComparison

def canonicalExceptions (q : Observation) (A : ℝ) (k j : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (2 ^ j)).filter (fun i => q ∈ canonicalMiss A k j i)

def ChordBounds (p : Observation) : Prop :=
  Directed p ∧ (∀ s t : I, p.1.1.2 s - p.1.1.2 t ≤ p.1.2 (s, t)) ∧
    (∀ s t : I, p.1.2 (s, t) ≤ dist (proj p.1 s) (proj p.1 t)) ∧
    (∀ s t : I, p.1.2 (s, t) ≤ 0 ↔ proj p.1 s = proj p.1 t)

variable {p q : Observation} {G : I → I → Prop} {x : ℝ → I}
  {N : ℕ} {a A B R u v : ℝ}

private theorem ray_step (hx : RayLift p q G x)
    (ha : 0 < a) (he : (N : ℝ) * a = depth q.1.1.2)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ N) :
    p.1.2 (x (u * a), x (v * a)) = (v - u) * a := by
  rw [sub_mul]
  exact hx.2.2.2 _ _ (mul_nonneg hu ha.le) (mul_le_mul_of_nonneg_right huv ha.le)
    ((mul_le_mul_of_nonneg_right hv ha.le).trans he.le)

private theorem ray_label (hx : RayLift p q G x) (hp : MetricBounds p.1) (hc : ChordBounds p)
    (ha : 0 < a) (he : (N : ℝ) * a = depth q.1.1.2)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ N) :
    |labelProfile p x a v - labelProfile p x a u| ≤ (v - u) * a := by
  unfold labelProfile
  rw [← ray_step hx ha he hu huv hv]
  exact abs_sub_le_iff.mpr ⟨(hc.2.1 _ _).trans (hp.2.2.1 _ _).le, hc.2.1 _ _⟩

private theorem ray_defect (hx : RayLift p q G x) (hc : ChordBounds p)
    (ha : 0 < a) (he : (N : ℝ) * a = depth q.1.1.2)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ N) (h : v - u ≤ B)
    (hcap : ∀ s t : I, p.1.2 (s, t) ≤ B * a → dist (proj p.1 s) (proj p.1 t) ≤ R) :
    |defect p x a v - defect p x a u| ≤ 2 * R := by
  have hd := ray_step hx ha he hu huv hv
  have h₁ := hcap _ _ (hd.le.trans (mul_le_mul_of_nonneg_right h ha.le))
  have h₂ := hd.ge.trans ((hc.2.2.1 _ _).trans h₁)
  have h₃ := abs_le.mp (abs_dist_sub_le (proj p.1 (x (u * a))) (proj p.1 (x (v * a)))
    (proj p.1 0))
  rw [dist_comm _ (proj p.1 0), dist_comm _ (proj p.1 0)] at h₃
  unfold defect
  exact abs_le.mpr ⟨by linarith only [h₁, h₂, h₃], by
    linarith only [h₁, h₂, h₃, mul_nonneg (sub_nonneg.mpr huv) ha.le]⟩

private theorem ray_ends (hx : RayLift p q G x) (hc : ChordBounds p)
    (ha : 0 < a) (he : (N : ℝ) * a = depth q.1.1.2) :
    defect p x a N - defect p x a 0 =
      dist (proj p.1 0) (proj p.1 p.2) - depth q.1.1.2 := by
  have hi : 0 ≤ depth q.1.1.2 := he ▸ mul_nonneg (Nat.cast_nonneg N) ha.le
  have h₀ := (hc.2.2.2 _ _).mp (hx.2.2.1 0 le_rfl hi).1.le
  have h₁ := (hc.2.2.2 _ _).mp ((hx.2.2.1 _ hi le_rfl).2.trans (sub_self _)).le
  unfold defect
  rw [he, zero_mul, h₁, ← h₀, dist_self, sub_zero, sub_zero]

private theorem potential (h : Correspondence p q G) (hp : MetricBounds p.1)
    (hq : MetricBounds q.1) (hx : RayLift p q G x) (hc : ChordBounds p)
    {j k l r : ℕ} (hl : l = 2 ^ (j - k)) (hlr : l ≤ r) (hr : r + l = 2 ^ j + 1)
    (h₀ : A⁻¹ ≤ depth q.1.1.2) (h₁ : depth q.1.1.2 ≤ A)
    (ha : 0 < a) (he : ((2 ^ j + 1 : ℕ) : ℝ) * a = depth q.1.1.2)
    (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hs : ∀ s t : I, p.1.2 (s, t) ≤ a → dist (proj p.1 s) (proj p.1 t) ≤ B)
    (he' : ∀ s t : I, p.1.2 (s, t) ≤ l * a → dist (proj p.1 s) (proj p.1 t) ≤ R) :
    defect p x a r - defect p x a l ≤
      2 * ((2 : ℝ) ^ j * (2 * B / ((4 / 3) ^ j)) +
        (2 + (canonicalExceptions q A k j).card) * (2 * B) + 2 * R) := by
  classical
  have hl₀ : 0 < l := by rw [hl]; positivity
  have hrn : r ≤ 2 ^ j := by omega
  have hrN : r ≤ 2 ^ j + 1 := by omega
  let cost (i : ℕ) : ℝ :=
    (if i = r - 1 then 1 else 0) + (if q ∈ canonicalMiss A k j i then 1 else 0)
  have hc₀ (i : ℕ) : 0 ≤ cost i := by unfold cost; split_ifs <;> norm_num
  have hh : ∀ i, l ≤ i → i < r →
      (i + 1 < r ∧ Chord.Contact (labelProfile p x a) (defect p x a) a
        ((4 / 3) ^ j) (2 ^ j + 1) (i + 1)) ∨ 1 ≤ cost i := by
    intro i hli hir
    by_cases hi : i + 1 < r
    · by_cases hec : q ∈ canonicalMiss A k j i
      · right
        unfold cost
        rw [ite_eq_left hec]
        split <;> norm_num
      left
      refine ⟨hi, contact_of_return h hp hq hx hc.1 ha (fun hm => hec
        ⟨h₀, h₁, by omega, by omega, a, ha, he, hm⟩)⟩
    right
    unfold cost
    rw [ite_eq_left (show i = r - 1 by omega)]
    split <;> norm_num
  have hsum : 1 + ∑ i ∈ Finset.range r, cost i ≤ 2 + (canonicalExceptions q A k j).card := by
    have hnt : r - 1 ∈ Finset.range r := Finset.mem_range.mpr (by omega)
    have ht := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hrn)
      (f := fun i => if q ∈ canonicalMiss A k j i then (1 : ℝ) else 0)
      (fun _ _ _ => by split <;> norm_num)
    unfold cost canonicalExceptions
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left hnt, ← Finset.sum_boole]
    linarith only [ht]
  have htail (t : ℝ) (hrt : (r : ℝ) ≤ t) (htN : t ≤ ((2 ^ j + 1 : ℕ) : ℝ)) :
      defect p x a r - defect p x a t ≤ 2 * R := by
    have hd : t - r ≤ l := by
      rw [← hr, Nat.cast_add] at htN
      linarith only [htN]
    exact (abs_sub_le_iff.mp
      (ray_defect hx hc ha he (Nat.cast_nonneg _) hrt htN hd he')).2
  have hlead (t : ℝ) (ht : 0 ≤ t) (htl : t ≤ l) :
      defect p x a t - defect p x a l ≤ 2 * R :=
    (abs_sub_le_iff.mp (ray_defect hx hc ha he ht htl
      (Nat.cast_le.mpr (hlr.trans hrN)) (sub_le_self _ ht) he')).2
  apply le_trans (Chord.contacts hlr hrN ha (by positivity) (by positivity) (by positivity)
    (fun _ _ => ray_label hx hp hc ha he)
    (fun _ _ hu huv hv huv' => ray_defect hx hc ha he hu huv hv huv'
      (fun _ _ hd => hs _ _ (by rwa [one_mul] at hd))) htail hlead cost hc₀ hh)
  have hr' : (r : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast hrn
  gcongr

theorem canonical_comparison (h : Correspondence p q G) (hp : MetricBounds p.1)
    (hq : MetricBounds q.1) (hx : RayLift p q G x) (hc : ChordBounds p)
    {j k : ℕ} (hl : 2 ^ (j - k) + 2 ^ (j - k) ≤ 2 ^ j + 1)
    (h₀ : A⁻¹ ≤ depth q.1.1.2) (h₁ : depth q.1.1.2 ≤ A)
    (ha : 0 < a) (he : ((2 ^ j + 1 : ℕ) : ℝ) * a = depth q.1.1.2)
    (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hs : ∀ s t : I, p.1.2 (s, t) ≤ a → dist (proj p.1 s) (proj p.1 t) ≤ B)
    (he' : ∀ s t : I, p.1.2 (s, t) ≤ ((2 ^ (j - k) : ℕ) : ℝ) * a →
      dist (proj p.1 s) (proj p.1 t) ≤ R) :
    dist (proj p.1 0) (proj p.1 p.2) ≤ depth q.1.1.2 + 8 * R +
      (2 + (canonicalExceptions q A k j).card + 2 ^ j * (3 / 4) ^ j) * (4 * B) := by
  let l : ℕ := 2 ^ (j - k)
  let N : ℕ := 2 ^ j + 1
  let r := N - l
  have h₁' : l ≤ r := Nat.le_sub_of_add_le hl
  have h₂' : r + l = N := Nat.sub_add_cancel ((Nat.le_add_right l l).trans hl)
  have h₃' : (N : ℝ) - (r : ℝ) ≤ l := by
    rw [← h₂', Nat.cast_add, add_sub_cancel_left]
  have he₀ := ray_ends hx hc ha he
  have he₁ := ray_defect hx hc ha he (le_refl 0) (Nat.cast_nonneg l)
    (Nat.cast_le.mpr ((Nat.le_add_right l l).trans hl)) (sub_le_self _ le_rfl) he'
  have he₂ := ray_defect hx hc ha he (Nat.cast_nonneg r)
    (Nat.cast_le.mpr (Nat.sub_le N l)) le_rfl h₃' he'
  have he₃ := potential h hp hq hx hc (j := j) (k := k) rfl h₁' h₂' h₀ h₁ ha he hB hR hs he'
  rw [div_eq_mul_inv, ← inv_pow, inv_div] at he₃
  linarith only [he₀, (abs_le.mp he₁).2, (abs_le.mp he₂).2, he₃]

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
