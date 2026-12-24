import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.FiniteWordAxisCriterion

/-! Cyclic conjugation puts every nonperipheral source word in a fixed
axis ball, except powers of the two unit blocks. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Spectral.FunnelPingPongProof WP.V5.Spectral.PrimitiveBlocks
open WP.Geometry.HyperbolicModel.Axial FreeGroup

private theorem mk_rotate_conjugate (l r : List Letter) :
    IsConj (mk (l ++ r)) (mk (r ++ l)) := by
  apply isConj_iff.mpr
  refine ⟨(mk l)⁻¹, ?_⟩
  rw [← mul_mk, ← mul_mk]
  group

private theorem trace_hyperbolic_of_word_conj (w : ℝ) {L M : List Letter}
    (hh : 2 < |Matrix.trace (sourceHom w (mk L)).val|)
    (h : IsConj (mk L) (mk M)) :
    2 < |Matrix.trace (sourceHom w (mk M)).val| := by
  obtain ⟨c,hc⟩ := isConj_iff.mp ((sourceHom w).map_isConj h)
  rw [← hc, trace_conjugate]
  exact hh

private theorem compact_conj_of_sign_break {R : ℝ} (hR : CompactOrbitSectorRadius R)
    (w : ℝ) (hw : 2 ≤ w) (L : List Letter) (h : IsCyclicallyReduced L)
    (hHyper : 2 < |Matrix.trace (sourceHom w (mk L)).val|)
    (hBreak : ¬ L.IsChain (fun p q => p.2 = q.2)) :
    ∃ M : List Letter, IsConj (mk L) (mk M) ∧ HasCompactAxis (sourceHom w (mk M)) R := by
  obtain ⟨l,r,p,q,hs,hCut⟩ := list_split_of_not_equal_sign_chain hBreak
  subst L
  have hc : IsCyclicallyReduced ((l ++ [p]) ++ q :: r) := by
    simpa [List.append_assoc] using h
  let M := (q :: r) ++ (l ++ [p])
  have hConj : IsConj (mk (l ++ p :: q :: r)) (mk M) := by
    simpa [M, List.append_assoc] using mk_rotate_conjugate (l ++ [p]) (q :: r)
  have hGen : q.1 ≠ p.1 := by
    intro he
    exact hs ((FreeGroup.isReduced_cons_cons.mp
      (List.IsChain.right_of_append h.1)).1 he.symm)
  refine ⟨M,hConj, axis_of_cyclicWord_end_shapes hR w hw M (isCyclicallyReduced_rotate hc)
    (trace_hyperbolic_of_word_conj w hHyper hConj) q p hGen ?_ ?_ (Or.inl hs.symm)⟩
  · exact ⟨r ++ (l ++ [p]),rfl⟩
  · exact ⟨(q :: r) ++ l,by simp [M,List.append_assoc]⟩

private theorem blockLetters_last_of_ne_nil (ps : List Block) (hps : ps ≠ [])
    (hNZ : ∀ p ∈ ps, p.1 ≠ 0 ∧ p.2 ≠ 0) :
    ∃ q : Block, ∃ L, blockLetters true ps = L ++ [powerLetter false q.2] := by
  rcases List.eq_nil_or_concat ps with he | ⟨xs,q,he⟩
  · exact (hps he).elim
  · have he' : ps = xs ++ [q] := by simpa only [List.concat_eq_append] using he
    have hm : q ∈ ps := by rw [he']; simp
    refine ⟨q,List.getLast?_eq_some_iff.mp ?_⟩
    rw [he']
    exact blockLetters_last true xs q (hNZ q hm).2

private theorem blockLetters_head_of_ne_nil (ps : List Block) (hps : ps ≠ [])
    (hNZ : ∀ p ∈ ps, p.1 ≠ 0 ∧ p.2 ≠ 0) :
    ∃ q : Block, ∃ L, blockLetters true ps = powerLetter true q.1 :: L := by
  cases ps with
  | nil => exact (hps rfl).elim
  | cons q ps =>
    exact ⟨q,List.head?_eq_some_iff.mp (blockLetters_head true q ps (hNZ q (by simp)).1)⟩

private theorem compact_axis_of_first_deep_block {R : ℝ} (hR : CompactOrbitSectorRadius R)
    (w : ℝ) (hw : 2 ≤ w) (p : Block) (ps : List Block)
    (hNZ : ∀ q ∈ p :: ps, q.1 ≠ 0 ∧ q.2 ≠ 0)
    (hHyper : 2 < |Matrix.trace (sourceHom w (mk (blockLetters true (p :: ps)))).val|)
    (hDeep : 2 ≤ p.1.natAbs) :
    HasCompactAxis (sourceHom w (mk (blockLetters true (p :: ps)))) R := by
  obtain ⟨q,ls,hLast⟩ := blockLetters_last_of_ne_nil (p :: ps) (by simp) hNZ
  obtain ⟨u,hu⟩ := powerLetters_cons_cons true hDeep
  have hFirstDeep : ∃ ls, blockLetters true (p :: ps) =
      powerLetter true p.1 :: powerLetter true p.1 :: ls :=
    ⟨u ++ (powerLetters false p.2 ++ blockLetters true ps), by rw [blockLetters_cons,hu]; rfl⟩
  obtain ⟨ts,hts⟩ := hFirstDeep
  exact axis_of_cyclicWord_end_shapes hR w hw _ (blockLetters_cyclicallyReduced true _ hNZ)
    hHyper (powerLetter true p.1) (powerLetter false q.2) (by simp [powerLetter])
    ⟨_,hts⟩ ⟨ls,hLast⟩ (Or.inr (Or.inl ⟨ts,hts⟩))

private theorem compact_axis_of_last_deep_block {R : ℝ} (hR : CompactOrbitSectorRadius R)
    (w : ℝ) (hw : 2 ≤ w) (ps : List Block) (p : Block)
    (hNZ : ∀ q ∈ ps ++ [p], q.1 ≠ 0 ∧ q.2 ≠ 0)
    (hHyper : 2 < |Matrix.trace (sourceHom w (mk (blockLetters true (ps ++ [p])))).val|)
    (hDeep : 2 ≤ p.2.natAbs) :
    HasCompactAxis (sourceHom w (mk (blockLetters true (ps ++ [p])))) R := by
  obtain ⟨q,ls,hFirst⟩ := blockLetters_head_of_ne_nil (ps ++ [p]) (by simp) hNZ
  obtain ⟨u,hu⟩ := powerLetters_snoc_snoc false hDeep
  have hLastDeep : ∃ ls, blockLetters true (ps ++ [p]) =
      ls ++ [powerLetter false p.2, powerLetter false p.2] :=
    ⟨(blockLetters true ps ++ powerLetters true p.1) ++ u, by
      rw [blockLetters_append,blockLetters_cons]
      change blockLetters true ps ++ (powerLetters true p.1 ++ (powerLetters false p.2 ++ [])) = _
      rw [List.append_nil, hu]
      simp only [List.append_assoc]⟩
  obtain ⟨ts,hts⟩ := hLastDeep
  exact axis_of_cyclicWord_end_shapes hR w hw _ (blockLetters_cyclicallyReduced true _ hNZ)
    hHyper (powerLetter true q.1) (powerLetter false p.2) (by simp [powerLetter])
    ⟨ls,hFirst⟩ ⟨ts ++ [powerLetter false p.2],by simpa [List.append_assoc] using hts⟩
    (Or.inr (Or.inr ⟨ts,hts⟩))

private theorem rotate_blocks_conjugate (ps qs : List Block) :
    IsConj (mk (blockLetters true (ps ++ qs))) (mk (blockLetters true (qs ++ ps))) := by
  rw [blockLetters_append, blockLetters_append]
  exact mk_rotate_conjugate _ _

private theorem belongs_powerLetter (a : Bool) {m : ℤ} (h : m ≠ 0) :
    powerLetter a m ∈ powerLetters a m := by
  obtain ⟨L,hL⟩ := powerLetters_cons a h
  rw [hL]
  exact List.mem_cons_self

private theorem exponents_equal_of_uniform_sign (s : Bool) (m : ℤ) (hAbs : m.natAbs = 1)
    (hs : decide (0 ≤ m) = s) : m = (if s then 1 else -1) := by
  rcases Int.natAbs_eq_iff.mp hAbs with h|h
  · norm_num at h
    subst m
    simp at hs
    simp [← hs]
  · norm_num at h
    subst m
    simp at hs
    simp [← hs]

private theorem equal_blocks_of_sign_chain (ps : List Block) (hps : ps ≠ [])
    (hNZ : ∀ p ∈ ps, p.1 ≠ 0 ∧ p.2 ≠ 0)
    (hSmall : ∀ p ∈ ps, p.1.natAbs = 1 ∧ p.2.natAbs = 1)
    (hChain : (blockLetters true ps).IsChain (fun p q => p.2 = q.2)) :
    ∃ e : Bool, ps = List.replicate ps.length ((if e then 1 else -1), (if e then 1 else -1)) := by
  obtain ⟨p,L,hL⟩ := blockLetters_head_of_ne_nil ps hps hNZ
  let e := (powerLetter true p.1).2
  have hSign (q : Letter) (hq : q ∈ blockLetters true ps) : q.2 = e := by
    rw [hL] at hChain hq
    exact letter_sign_eq_head_of_chain (powerLetter true p.1) hChain q hq
  refine ⟨e, List.eq_replicate_of_mem ?_⟩
  intro q hq
  obtain ⟨hm,hn⟩ := hNZ q hq
  have hmem1 : powerLetter true q.1 ∈ blockLetters true ps :=
    List.mem_flatMap.mpr ⟨q,hq,List.mem_append_left _ (belongs_powerLetter true hm)⟩
  have hmem2 : powerLetter false q.2 ∈ blockLetters true ps :=
    List.mem_flatMap.mpr ⟨q,hq,List.mem_append_right _ (belongs_powerLetter false hn)⟩
  exact Prod.ext (exponents_equal_of_uniform_sign e q.1 (hSmall q hq).1 (hSign _ hmem1))
    (exponents_equal_of_uniform_sign e q.2 (hSmall q hq).2 (hSign _ hmem2))

theorem compact_axis_or_unit_blocks {R : ℝ} (hR : CompactOrbitSectorRadius R)
    (w : ℝ) (hw : 2 ≤ w) (ps : List Block) (hps : ps ≠ [])
    (hNZ : ∀ p ∈ ps, p.1 ≠ 0 ∧ p.2 ≠ 0)
    (hHyper : 2 < |Matrix.trace (sourceHom w (mk (blockLetters true ps))).val|) :
    (∃ L : List Letter, IsConj (mk (blockLetters true ps)) (mk L) ∧
      HasCompactAxis (sourceHom w (mk L)) R) ∨
    (∃ e : Bool, ps = List.replicate ps.length ((if e then 1 else -1), (if e then 1 else -1))) := by
  by_cases hChain : (blockLetters true ps).IsChain (fun p q => p.2 = q.2)
  · by_cases hDeep : ∃ p ∈ ps, 2 ≤ p.1.natAbs ∨ 2 ≤ p.2.natAbs
    · left
      obtain ⟨p,hp,hpDeep⟩ := hDeep
      obtain ⟨ls,rs,he⟩ := List.mem_iff_append.mp hp
      subst ps
      rcases hpDeep with hA | hB
      · have hConj := rotate_blocks_conjugate ls (p :: rs)
        refine ⟨blockLetters true (p :: (rs ++ ls)),hConj,?_⟩
        apply compact_axis_of_first_deep_block hR w hw
        · intro q hq
          exact hNZ q (by simpa [or_left_comm,or_comm,or_assoc] using hq)
        · exact trace_hyperbolic_of_word_conj w hHyper hConj
        · exact hA
      · have hConj : IsConj (mk (blockLetters true (ls ++ p :: rs)))
            (mk (blockLetters true ((rs ++ ls) ++ [p]))) := by
          simpa [List.append_assoc] using rotate_blocks_conjugate (ls ++ [p]) rs
        refine ⟨blockLetters true ((rs ++ ls) ++ [p]),hConj,?_⟩
        apply compact_axis_of_last_deep_block hR w hw
        · intro q hq
          exact hNZ q (by simpa [or_left_comm,or_comm,or_assoc] using hq)
        · exact trace_hyperbolic_of_word_conj w hHyper hConj
        · exact hB
    · right
      apply equal_blocks_of_sign_chain ps hps hNZ _ hChain
      intro p hp
      have hn := hNZ p hp
      have hA := Int.natAbs_pos.mpr hn.1
      have hB := Int.natAbs_pos.mpr hn.2
      exact ⟨by by_contra! he; exact hDeep ⟨p,hp,Or.inl (by omega)⟩,
        by by_contra! he; exact hDeep ⟨p,hp,Or.inr (by omega)⟩⟩
  · exact Or.inl (compact_conj_of_sign_break hR w hw _ (blockLetters_cyclicallyReduced true _ hNZ)
      hHyper hChain)

end WP.V5.Spectral.SchulzeExact
