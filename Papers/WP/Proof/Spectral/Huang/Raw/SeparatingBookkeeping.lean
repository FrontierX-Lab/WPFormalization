import Papers.WP.Proof.Spectral.Huang.RawUpper.SeparatingTailDefinitions

noncomputable section
namespace WP.V5.Spectral.RawFollowup
open WP

def leftComplexity {g n : ℕ} (q : SeparatingAllocation g n) :=
  complexity q.val.1 (q.val.2+1)
def rightComplexity {g n : ℕ} (q : SeparatingAllocation g n) :=
  complexity (g-q.val.1) (n-q.val.2+1)

lemma left_stable {g n : ℕ} (q : SeparatingAllocation g n) :
    Stable q.val.1 (q.val.2+1) := by
  have h := q.property.1
  unfold Stable
  omega

lemma right_stable {g n : ℕ} (q : SeparatingAllocation g n) :
    Stable (g-q.val.1) (n-q.val.2+1) := by
  have h := q.property.2
  unfold Stable
  omega

lemma left_complexity_pos {g n : ℕ} (q : SeparatingAllocation g n) : 1 ≤ leftComplexity q := by
  have h := left_stable q
  unfold Stable leftComplexity complexity at *
  omega

lemma right_complexity_pos {g n : ℕ} (q : SeparatingAllocation g n) : 1 ≤ rightComplexity q := by
  have h := right_stable q
  unfold Stable rightComplexity complexity at *
  omega

lemma separating_complexity_budget {g n : ℕ} (q : SeparatingAllocation g n) :
    leftComplexity q+rightComplexity q = complexity g n := by
  have hi : (q.val.1:ℕ) ≤ g := Nat.le_of_lt_succ q.val.1.isLt
  have ha : (q.val.2:ℕ) ≤ n := Nat.le_of_lt_succ q.val.2.isLt
  have hl := q.property.1
  have hr := q.property.2
  unfold leftComplexity rightComplexity complexity
  omega

lemma separating_deficit_eq {g n : ℕ} (q : SeparatingAllocation g n) :
    separatingDeficit q = min (leftComplexity q) (rightComplexity q) := by
  have hl := q.property.1
  have hr := q.property.2
  unfold separatingDeficit leftComplexity rightComplexity complexity
  congr 1

lemma separating_deficit_pos {g n : ℕ} (q : SeparatingAllocation g n) : 1 ≤ separatingDeficit q := by
  rw [separating_deficit_eq]
  exact le_min (left_complexity_pos q) (right_complexity_pos q)

lemma separating_deficit_le_half {g n : ℕ} (q : SeparatingAllocation g n) :
    2*separatingDeficit q ≤ ambientFactorialIndex g n+1 := by
  have hc := separating_complexity_budget q
  have hl := left_complexity_pos q
  have hr := right_complexity_pos q
  rw [separating_deficit_eq]
  simp only [complexity,ambientFactorialIndex] at hc ⊢
  omega

lemma separating_min_cusp_bound {g n : ℕ} (q : SeparatingAllocation g n) :
    (leftComplexity q ≤ rightComplexity q → (q.val.2:ℕ) ≤ separatingDeficit q+1) ∧
    (rightComplexity q ≤ leftComplexity q → n-q.val.2 ≤ separatingDeficit q+1) := by
  rw [separating_deficit_eq]
  constructor
  · intro h
    rw [min_eq_left h]
    have hs := q.property.1
    unfold leftComplexity complexity
    omega
  · intro h
    rw [min_eq_right h]
    have hs := q.property.2
    unfold rightComplexity complexity
    omega

end WP.V5.Spectral.RawFollowup
