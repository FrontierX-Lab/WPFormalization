import Papers.WP.Proof.Spectral.Funnel.PrimitiveBlocks.Generation
import Papers.WP.Proof.Spectral.Funnel.PingPong.FreeParabolicRepresentation
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

/-! The nonzero alternating integral blocks of the original surface
expressed as literal cyclically reduced signed letters. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Spectral.FunnelPingPongProof
open WP.V5.Spectral.PrimitiveBlocks
open FreeGroup
open scoped MatrixGroups

abbrev SignedLetter := Bool × Bool

def powerLetter (a : Bool) (m : ℤ) : SignedLetter := (a, decide (0 ≤ m))

def powerLetters (a : Bool) (m : ℤ) : List SignedLetter :=
  List.replicate m.natAbs (powerLetter a m)

def blockLetters (a : Bool) (ps : List Block) : List SignedLetter :=
  ps.flatMap fun p => powerLetters a p.1 ++ powerLetters (!a) p.2

theorem blockLetters_append (a : Bool) (ps qs : List Block) :
    blockLetters a (ps ++ qs) = blockLetters a ps ++ blockLetters a qs :=
  List.flatMap_append

theorem blockLetters_cons (a : Bool) (p : Block) (ps : List Block) :
    blockLetters a (p :: ps) = powerLetters a p.1 ++ (powerLetters (!a) p.2 ++ blockLetters a ps) := by
  simp only [blockLetters, List.flatMap_cons, List.append_assoc]

private theorem powerLetters_word (a : Bool) (m : ℤ) :
    mk (powerLetters a m) = (of a) ^ m := by
  rw [powerLetters, powerLetter, ← toWord_of_zpow (a := a) (n := m), mk_toWord]

theorem sourceHom_blockLetters (w : ℝ) (a : Bool) (ps : List Block) :
    sourceHom w (mk (blockLetters a ps)) =
      blockProduct (sourceGenerator w a) (sourceGenerator w (!a)) ps := by
  induction ps with
  | nil => exact map_one (sourceHom w)
  | cons p ps ih =>
    change sourceHom w (mk ((powerLetters a p.1 ++ powerLetters (!a) p.2) ++ blockLetters a ps)) =
      blockElement (sourceGenerator w a) (sourceGenerator w (!a)) p *
        blockProduct (sourceGenerator w a) (sourceGenerator w (!a)) ps
    rw [← mul_mk, _root_.map_mul, ih, ← mul_mk, _root_.map_mul, powerLetters_word, powerLetters_word]
    simp [sourceHom, blockElement]

theorem powerLetters_cons (a : Bool) {m : ℤ} (h : m ≠ 0) :
    ∃ L, powerLetters a m = powerLetter a m :: L := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (by simpa using h : m.natAbs ≠ 0)
  exact ⟨List.replicate n (powerLetter a m), by rw [powerLetters, hn, List.replicate_succ]⟩

theorem powerLetters_snoc (a : Bool) {m : ℤ} (h : m ≠ 0) :
    ∃ L, powerLetters a m = L ++ [powerLetter a m] := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (by simpa using h : m.natAbs ≠ 0)
  exact ⟨List.replicate n (powerLetter a m), by rw [powerLetters, hn, List.replicate_succ']⟩

theorem powerLetters_cons_cons (a : Bool) {m : ℤ} (h : 2 ≤ m.natAbs) :
    ∃ L, powerLetters a m = powerLetter a m :: powerLetter a m :: L := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le h
  refine ⟨List.replicate n (powerLetter a m), ?_⟩
  unfold powerLetters
  rw [hn, List.replicate_add]
  rfl

theorem powerLetters_snoc_snoc (a : Bool) {m : ℤ} (h : 2 ≤ m.natAbs) :
    ∃ L, powerLetters a m = L ++ [powerLetter a m, powerLetter a m] := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le h
  refine ⟨List.replicate n (powerLetter a m), ?_⟩
  unfold powerLetters
  rw [hn, Nat.add_comm, List.replicate_add]
  rfl

private theorem powerLetters_reduced (a : Bool) (m : ℤ) : IsReduced (powerLetters a m) := by
  have h := isReduced_toWord (x := (of a) ^ m)
  convert h using 1
  exact (toWord_of_zpow a m).symm

private theorem powerLetters_head (a : Bool) {m : ℤ} (h : m ≠ 0) :
    (powerLetters a m).head? = some (powerLetter a m) := by
  obtain ⟨L, hL⟩ := powerLetters_cons a h
  rw [hL]
  rfl

private theorem powerLetters_last (a : Bool) {m : ℤ} (h : m ≠ 0) :
    (powerLetters a m).getLast? = some (powerLetter a m) := by
  obtain ⟨L, hL⟩ := powerLetters_snoc a h
  rw [hL]
  simp

theorem blockLetters_head (a : Bool) (p : Block) (ps : List Block) (h : p.1 ≠ 0) :
    (blockLetters a (p :: ps)).head? = some (powerLetter a p.1) := by
  change ((powerLetters a p.1 ++ powerLetters (!a) p.2) ++ blockLetters a ps).head? = _
  simp [powerLetters_head a h]

theorem blockLetters_last (a : Bool) (ps : List Block) (p : Block) (h : p.2 ≠ 0) :
    (blockLetters a (ps ++ [p])).getLast? = some (powerLetter (!a) p.2) := by
  rw [blockLetters_append]
  rw [blockLetters_cons]
  simp [blockLetters, powerLetters_last (!a) h]

private theorem blockLetters_iter_reduced (a : Bool) (ps : List Block)
    (h : ∀ p ∈ ps, p.1 ≠ 0 ∧ p.2 ≠ 0) : IsReduced (blockLetters a ps) := by
  induction ps with
  | nil => exact IsReduced.nil
  | cons p ps ih =>
    obtain ⟨hm, hn⟩ := h p (by simp)
    rw [blockLetters_cons]
    apply List.IsChain.append (powerLetters_reduced a p.1)
    · apply List.IsChain.append (powerLetters_reduced (!a) p.2)
      · exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
      · intro x hx y hy
        rw [powerLetters_last (!a) hn] at hx
        obtain rfl := Option.mem_some_iff.mp hx
        cases ps with
        | nil => simp [blockLetters] at hy
        | cons q qs =>
          rw [blockLetters_head a q qs (h q (by simp)).1] at hy
          obtain rfl := Option.mem_some_iff.mp hy
          cases a <;> simp [powerLetter]
    · intro x hx y hy
      rw [powerLetters_last a hm] at hx
      obtain rfl := Option.mem_some_iff.mp hx
      rw [List.head?_append, powerLetters_head (!a) hn] at hy
      obtain rfl := Option.mem_some_iff.mp hy
      cases a <;> simp [powerLetter]

theorem blockLetters_cyclicallyReduced (a : Bool) (ps : List Block)
    (h : ∀ p ∈ ps, p.1 ≠ 0 ∧ p.2 ≠ 0) : IsCyclicallyReduced (blockLetters a ps) := by
  refine ⟨blockLetters_iter_reduced a ps h, ?_⟩
  intro x hx y hy
  cases ps with
  | nil => simp [blockLetters] at hx
  | cons p ps =>
    rw [blockLetters_head a p ps (h p (by simp)).1] at hy
    obtain rfl := Option.mem_some_iff.mp hy
    obtain ⟨ls, q, he⟩ : ∃ ls : List Block, ∃ q : Block, p :: ps = ls ++ [q] := by
      rcases List.eq_nil_or_concat (p :: ps) with he | ⟨ls,q,he⟩
      · simp at he
      · exact ⟨ls,q,by simpa only [List.concat_eq_append] using he⟩
    have hq : q ∈ p :: ps := by rw [he]; simp
    rw [he, blockLetters_last a ls q (h q hq).2] at hx
    obtain rfl := Option.mem_some_iff.mp hx
    cases a <;> simp [powerLetter]

end WP.V5.Spectral.SchulzeExact
