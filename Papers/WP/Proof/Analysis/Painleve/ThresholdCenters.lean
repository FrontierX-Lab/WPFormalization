import Papers.WP.Proof.Analysis.Painleve.FiniteIndexedDetour
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Order.Fin.Basic

noncomputable section
namespace WP.Analysis.PainleveLineContinuation

def appendCenters {n : ℕ} (c : Fin n → ℝ) (x : ℝ) : Fin (n+1) → ℝ := Fin.snoc c x

theorem appendCenters_last {n : ℕ} (c : Fin n → ℝ) (x : ℝ) :
    appendCenters c x (Fin.last n)=x := Fin.snoc_last (α := fun _ => ℝ) x c

theorem appendCenters_castSucc {n : ℕ} (c : Fin n → ℝ) (x : ℝ) (i : Fin n) :
    appendCenters c x i.castSucc=c i := Fin.snoc_castSucc (α := fun _ => ℝ) x c i

/-- Separated finite centers cannot accumulate inside a fixed finite line. -/
theorem threshold_centers_count_bound {n : ℕ} {c : Fin n → ℝ} {r L : ℝ}
    (hfirst : ∀ hn : 0<n, r≤c ⟨0,hn⟩)
    (hgap : ∀ (i : ℕ) (hi : i+1<n), r≤c ⟨i+1,hi⟩-c ⟨i,by omega⟩)
    (hupper : ∀ i, c i≤L) (hL : 0≤L) : (n : ℝ)*r≤L := by
  have hbound : ∀ (k : ℕ) (hk : k<n), ((k+1 : ℕ) : ℝ)*r≤c ⟨k,hk⟩ := by
    intro k
    induction k with
    | zero => intro hk; simpa using hfirst hk
    | succ k ih =>
      intro hk
      have hp := ih (show k<n by omega)
      have hg := hgap k hk
      norm_num only [Nat.cast_add,Nat.cast_one] at hp ⊢
      linarith
  by_cases hn : n=0
  · subst n
    simpa using hL
  · have hp := hbound (n-1) (by omega)
    have he : n-1+1=n := by omega
    rw [he] at hp
    exact hp.trans (hupper _)

theorem threshold_centers_monotone {n : ℕ} {c : Fin n → ℝ} {r : ℝ} (hr : 0≤r)
    (hgap : ∀ (i : ℕ) (hi : i+1<n), r<c ⟨i+1,hi⟩-c ⟨i,by omega⟩) : Monotone c := by
  cases n with
  | zero => intro i; exact Fin.elim0 i
  | succ n =>
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    have h := hgap i.val (by omega)
    change c ⟨i.val,by omega⟩≤c ⟨i.val+1,by omega⟩
    linarith

theorem snoc_centers_old {n : ℕ} (c : Fin n → ℝ) (x : ℝ) (i : ℕ) (hi : i<n) :
    appendCenters c x ⟨i,by omega⟩=c ⟨i,hi⟩ := Fin.snoc_castSucc (α := fun _ => ℝ) x c ⟨i,hi⟩

/-- Appending a genuine new hit strictly after the current disk endpoint
preserves strict center spacing. -/
theorem snoc_centers_spacing {n : ℕ} {c : Fin n → ℝ} {r q x : ℝ}
    (hgap : ∀ (i : ℕ) (hi : i+1<n), r<c ⟨i+1,hi⟩-c ⟨i,by omega⟩)
    (hfull : ∀ i, c i+r≤q) (hx : q<x) :
    ∀ (i : ℕ) (hi : i+1<n+1),
      r<appendCenters c x ⟨i+1,hi⟩-appendCenters c x ⟨i,by omega⟩ := by
  intro i hi
  by_cases hin : i+1<n
  · rw [snoc_centers_old c x (i+1) hin,snoc_centers_old c x i (by omega)]
    exact hgap i hin
  · have he : (⟨i+1,hi⟩ : Fin (n+1))=Fin.last n := by ext; simp only [Fin.val_last]; omega
    rw [he,appendCenters_last,snoc_centers_old c x i (by omega)]
    linarith [hfull ⟨i,by omega⟩]

theorem snoc_centers_first {n : ℕ} {c : Fin n → ℝ} {r x : ℝ}
    (hfirst : ∀ hn : 0<n, r≤c ⟨0,hn⟩) (hx : r≤x) :
    ∀ hn : 0<n+1, r≤appendCenters c x ⟨0,hn⟩ := by
  intro hn
  by_cases h0 : n=0
  · subst n
    exact hx
  · rw [snoc_centers_old c x 0 (by omega)]
    exact hfirst (by omega)

end WP.Analysis.PainleveLineContinuation
