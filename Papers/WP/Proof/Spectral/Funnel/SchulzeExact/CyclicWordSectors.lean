import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.UniformDeckSeparation
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

/-! Passing the original signed-sector estimates to both ends of every
literal cyclically reduced source word and every positive power. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Spectral.FunnelPingPongProof
open FreeGroup

abbrev Letter := Bool × Bool

theorem isCyclicallyReduced_rotate {L M : List Letter} (h : IsCyclicallyReduced (L ++ M)) :
    IsCyclicallyReduced (M ++ L) := by
  rcases L with _ | ⟨x,L⟩
  · simpa using h
  rcases M with _ | ⟨y,M⟩
  · simpa using h
  have hp := (List.isChain_append.mp h.1)
  have hL : (x :: L).head? = some x := rfl
  have hM : (y :: M).head? = some y := rfl
  have hLMHead : ((x :: L) ++ y :: M).head? = some x := rfl
  have hMLHead : ((y :: M) ++ x :: L).head? = some y := rfl
  have hLMLast := List.getLast?_append_of_ne_nil (x :: L) (l₂ := y :: M) (by simp)
  have hMLLast := List.getLast?_append_of_ne_nil (y :: M) (l₂ := x :: L) (by simp)
  refine ⟨List.isChain_append.mpr ⟨hp.2.1, hp.1, ?_⟩, ?_⟩
  · intro a ha b hb
    exact h.2 a (by rwa [hLMLast]) b (by rwa [hLMHead, ← hL])
  · intro a ha b hb
    exact hp.2.2 a (by rwa [hMLLast] at ha) b (by rwa [hMLHead, ← hM] at hb)

private theorem word_pow_of_cyclicallyReduced {L : List Letter} (h : IsCyclicallyReduced L)
    (n : ℕ) :
    ((mk L : FreeGroup Bool) ^ n).toWord = (List.replicate n L).flatten := by
  rw [toWord_pow, toWord_mk, h.isReduced.reduce_eq, (h.flatten_replicate _).isReduced.reduce_eq]

private theorem word_inv_pow_of_cyclicallyReduced {L : List Letter} (h : IsCyclicallyReduced L)
    (n : ℕ) :
    (((mk L : FreeGroup Bool)⁻¹) ^ n).toWord = invRev ((List.replicate n L).flatten) := by
  rw [inv_pow, toWord_inv, word_pow_of_cyclicallyReduced h]

private theorem sourceHom_cons (w : ℝ) (p : Letter) (L : List Letter) :
    sourceHom w (mk (p :: L)) = sourceLetter w p * sourceHom w (mk L) := by
  rw [sourceHom_mk, sourceWord_cons, sourceHom_mk]

private theorem source_word_deep_sector (w : ℝ) (hw : 2 ≤ w) {x : FreeGroup Bool}
    {p : Letter} {L : List Letter} (h : x.toWord = p :: p :: L) :
    2 * w - 1 ≤ letterSign p.2 * signedCoordinate p.1 (sourceHom w x • UpperHalfPlane.I) := by
  have hr := FreeGroup.isReduced_toWord (x := x)
  rw [h] at hr
  have ht := (FreeGroup.isReduced_cons_cons.mp hr).2
  have hs : (mk (p :: L)).toWord = p :: L := (toWord_mk).trans ht.reduce_eq
  have hS := source_word_sector_closed w hw hs
  have hh : x = mk (p :: p :: L) := by rw [← h, mk_toWord]
  rw [hh, sourceHom_cons, mul_smul, signed_coordinate_letter]
  unfold WordSector at hS
  linarith

theorem cyclicSourceOrbit_sector (w : ℝ) (hw : 2 ≤ w) (p : Letter) (L : List Letter)
    (h : IsCyclicallyReduced (p :: L)) (n : ℕ) :
    1 ≤ letterSign p.2 * signedCoordinate p.1 ((sourceHom w (mk (p :: L))) ^ (n + 1) •
      UpperHalfPlane.I) := by
  have hword := word_pow_of_cyclicallyReduced h (n + 1)
  rw [List.replicate_succ, List.flatten_cons, List.cons_append] at hword
  have hs := source_word_sector_closed w hw hword
  rw [map_pow] at hs
  unfold WordSector at hs
  linarith

theorem cyclicSourceOrbit_deep_sector (w : ℝ) (hw : 2 ≤ w) (p : Letter) (L : List Letter)
    (h : IsCyclicallyReduced (p :: p :: L)) (n : ℕ) :
    3 ≤ letterSign p.2 * signedCoordinate p.1 ((sourceHom w (mk (p :: p :: L))) ^ (n + 1) •
      UpperHalfPlane.I) := by
  have hword := word_pow_of_cyclicallyReduced h (n + 1)
  rw [List.replicate_succ, List.flatten_cons, List.cons_append, List.cons_append] at hword
  have hs := source_word_deep_sector w hw hword
  rw [map_pow] at hs
  linarith

theorem cyclicSourceOrbit_inverse_sector (w : ℝ) (hw : 2 ≤ w) (p : Letter) (L : List Letter)
    (h : IsCyclicallyReduced (L ++ [p])) (n : ℕ) :
    1 ≤ letterSign (!p.2) * signedCoordinate p.1
      ((sourceHom w (mk (L ++ [p])))⁻¹ ^ (n + 1) • UpperHalfPlane.I) := by
  have hword := word_inv_pow_of_cyclicallyReduced h (n + 1)
  rw [List.replicate_succ', List.flatten_concat, invRev_append, invRev_append] at hword
  change _ = (p.1, !p.2) :: _ at hword
  have hs := source_word_sector_closed w hw hword
  unfold WordSector at hs
  simp only [map_pow, _root_.map_inv] at hs
  exact (show 1 ≤ w - 1 by linarith).trans hs

theorem cyclicSourceOrbit_inverse_deep_sector (w : ℝ) (hw : 2 ≤ w) (p : Letter) (L : List Letter)
    (h : IsCyclicallyReduced (L ++ [p, p])) (n : ℕ) :
    3 ≤ letterSign (!p.2) * signedCoordinate p.1
      ((sourceHom w (mk (L ++ [p, p])))⁻¹ ^ (n + 1) • UpperHalfPlane.I) := by
  have hword := word_inv_pow_of_cyclicallyReduced h (n + 1)
  rw [List.replicate_succ', List.flatten_concat, invRev_append, invRev_append] at hword
  change _ = (p.1, !p.2) :: (p.1, !p.2) :: _ at hword
  have hs := source_word_deep_sector w hw hword
  simp only [map_pow, _root_.map_inv] at hs
  exact (show 3 ≤ 2 * w - 1 by linarith).trans hs

end WP.V5.Spectral.SchulzeExact
