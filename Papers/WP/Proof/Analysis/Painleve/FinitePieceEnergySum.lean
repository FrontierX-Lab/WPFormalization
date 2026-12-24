import Papers.WP.Proof.Analysis.Painleve.PhysicalDetourPieces

noncomputable section
namespace WP.Analysis.HuYanDetour
open scoped BigOperators

/-- A finite sum bound using actual endpoint joins. It applies to any complex
quantity evaluated at the endpoints of the actual geometric pieces. -/
theorem finite_piece_variation_bound (n : ℕ) (P : Fin (n+1) → Piece)
    (E : ℂ → ℂ) (B : Fin (n+1) → ℝ)
    (hjoin : ∀ k : Fin n, (P k.castSucc).eval 1=(P k.succ).eval 0)
    (hstep : ∀ k, ‖E ((P k).eval 1)-E ((P k).eval 0)‖≤B k) :
    ‖E ((P (Fin.last n)).eval 1)-E ((P 0).eval 0)‖≤∑ k, B k := by
  induction n with
  | zero => simpa using hstep 0
  | succ n ih =>
    have hprev := ih (fun k => P k.castSucc) (fun k => B k.castSucc)
      (fun k => hjoin k.castSucc) (fun k => hstep k.castSucc)
    have hlast := hstep (Fin.last (n+1))
    have he := hjoin (Fin.last n)
    have htri := norm_sub_le_norm_sub_add_norm_sub (E ((P (Fin.last (n+1))).eval 1))
      (E ((P (Fin.last (n+1))).eval 0)) (E ((P 0).eval 0))
    simp only [Fin.succ_last] at he
    simp only [he,Fin.castSucc_zero] at hprev
    rw [Fin.sum_univ_castSucc]
    linarith

end WP.Analysis.HuYanDetour
