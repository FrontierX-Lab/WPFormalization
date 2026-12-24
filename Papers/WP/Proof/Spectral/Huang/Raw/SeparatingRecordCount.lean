import Papers.WP.Proof.Spectral.Huang.Raw.SeparatingBookkeeping
import Mathlib.Data.Fintype.Prod

noncomputable section
namespace WP.V5.Spectral.RawFollowup
open WP
attribute [local instance] Classical.propDecidable

abbrev SeparatingDeficitAllocation (g n d : ℕ) :=
  {q : SeparatingAllocation g n // separatingDeficit q=d}
instance (g n d : ℕ) : Fintype (SeparatingDeficitAllocation g n d) := Fintype.ofFinite _

lemma left_eq_deficit {g n : ℕ} (q : SeparatingAllocation g n)
    (h : leftComplexity q ≤ rightComplexity q) : leftComplexity q=separatingDeficit q := by
  rw [separating_deficit_eq,min_eq_left h]
lemma right_eq_deficit {g n : ℕ} (q : SeparatingAllocation g n)
    (h : ¬leftComplexity q ≤ rightComplexity q) : rightComplexity q=separatingDeficit q := by
  rw [separating_deficit_eq,min_eq_right (le_of_not_ge h)]

def separatingRecordCode {g n d : ℕ} (q : SeparatingDeficitAllocation g n d) : Fin 2 × Fin (d+2) :=
  if h : leftComplexity q.val ≤ rightComplexity q.val then
    ⟨0,⟨q.val.val.1,by
      have he := (left_eq_deficit q.val h).trans q.property
      have hs := q.val.property.1
      unfold leftComplexity complexity at he
      omega⟩⟩
  else
    ⟨1,⟨g-q.val.val.1,by
      have he := (right_eq_deficit q.val h).trans q.property
      have hs := q.val.property.2
      unfold rightComplexity complexity at he
      omega⟩⟩

lemma separatingRecordCode_injective (g n d : ℕ) :
    Function.Injective (separatingRecordCode (g:=g) (n:=n) (d:=d)) := by
  intro q r he
  have hiq : (q.val.val.1:ℕ) ≤ g := Nat.le_of_lt_succ q.val.val.1.isLt
  have hir : (r.val.val.1:ℕ) ≤ g := Nat.le_of_lt_succ r.val.val.1.isLt
  have haq : (q.val.val.2:ℕ) ≤ n := Nat.le_of_lt_succ q.val.val.2.isLt
  have har : (r.val.val.2:ℕ) ≤ n := Nat.le_of_lt_succ r.val.val.2.isLt
  by_cases hq : leftComplexity q.val ≤ rightComplexity q.val <;>
    by_cases hr : leftComplexity r.val ≤ rightComplexity r.val
  · have hi := congrArg (fun z : Fin 2 × Fin (d+2) => z.2.val) he
    simp only [separatingRecordCode,dite_eq_left hq,dite_eq_left hr] at hi
    have hqL := (left_eq_deficit q.val hq).trans q.property
    have hrL := (left_eq_deficit r.val hr).trans r.property
    have hqs := q.val.property.1
    have hrs := r.val.property.1
    unfold leftComplexity complexity at hqL hrL
    have ha : (q.val.val.2:ℕ)=(r.val.val.2:ℕ) := by omega
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext (Fin.ext hi) (Fin.ext ha)
  · have hh := congrArg Prod.fst he
    norm_num [separatingRecordCode,hq,hr] at hh
  · have hh := congrArg Prod.fst he
    norm_num [separatingRecordCode,hq,hr] at hh
  · have hi := congrArg (fun z : Fin 2 × Fin (d+2) => z.2.val) he
    simp only [separatingRecordCode,dite_eq_right hq,dite_eq_right hr] at hi
    have hqR := (right_eq_deficit q.val hq).trans q.property
    have hrR := (right_eq_deficit r.val hr).trans r.property
    have hqs := q.val.property.2
    have hrs := r.val.property.2
    unfold rightComplexity complexity at hqR hrR
    have hg : (q.val.val.1:ℕ)=(r.val.val.1:ℕ) := by omega
    have ha : (q.val.val.2:ℕ)=(r.val.val.2:ℕ) := by omega
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext (Fin.ext hg) (Fin.ext ha)

/-- Ordered records include both central ties; the two-side code retains them. -/
theorem separating_deficit_allocation_count (g n d : ℕ) :
    Fintype.card (SeparatingDeficitAllocation g n d) ≤ 2*(d+2) := by
  simpa only [Fintype.card_prod,Fintype.card_fin] using
    Fintype.card_le_of_injective separatingRecordCode (separatingRecordCode_injective g n d)

end WP.V5.Spectral.RawFollowup
