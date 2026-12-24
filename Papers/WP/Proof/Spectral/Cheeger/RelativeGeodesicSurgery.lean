import Mathlib

/-! Scalar length and area budgets for the finite surgeries in Lemma M.1. -/

namespace WP.Spectral.RelativeGeodesic

/-- At most two boundary circles are used per surviving proper arc.
Every such arc costs at least twice the collar width. -/
theorem collar_strip_budget {Arc : Type*} {Circle : Type*} [Fintype Arc] [Fintype Circle]
    (endpoint : Arc × Fin 2 → Circle) (hsur : Function.Surjective endpoint)
    (arcLength : Arc → ℝ) (stripLength : Circle → ℝ)
    {w δ L : ℝ} (hw : 0 < w) (hδ : 0 ≤ δ)
    (harc : ∀ a, 2 * w ≤ arcLength a) (hstrip : ∀ b, stripLength b ≤ δ / 2)
    (hL : ∑ a, arcLength a ≤ L) :
    ∑ b, stripLength b ≤ δ / (2 * w) * L := by
  have hcard_nat : Fintype.card Circle ≤ Fintype.card Arc * 2 := by
    simpa using Fintype.card_le_of_surjective endpoint hsur
  have hcard : (Fintype.card Circle : ℝ) ≤ (Fintype.card Arc : ℝ) * 2 := by
    exact_mod_cast hcard_nat
  have hArc : (Fintype.card Arc : ℝ) * (2 * w) ≤ L := by
    simpa [nsmul_eq_mul] using (Finset.sum_le_sum fun a _ => harc a).trans hL
  calc
    ∑ b, stripLength b ≤ (Fintype.card Circle : ℝ) * (δ / 2) := by
      simpa [nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.univ) (fun b _ => hstrip b)
    _ ≤ ((Fintype.card Arc : ℝ) * 2) * (δ / 2) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (δ / (2 * w)) * ((Fintype.card Arc : ℝ) * (2 * w)) := by
      field_simp [hw.ne']
    _ ≤ δ / (2 * w) * L :=
      mul_le_mul_of_nonneg_left hArc (by positivity)

/-- Add the area charges of finitely many deleted disk components. -/
theorem removed_disk_area_budget {Piece : Type*} [Fintype Piece]
    (pieceLength removedArea : Piece → ℝ) {L : ℝ}
    (hPiece : ∀ p, removedArea p ≤ 2 * pieceLength p)
    (hLength : ∑ p, pieceLength p ≤ L) :
    ∑ p, removedArea p ≤ 2 * L := by
  calc
    ∑ p, removedArea p ≤ ∑ p, 2 * pieceLength p := Finset.sum_le_sum fun p _ => hPiece p
    _ = 2 * ∑ p, pieceLength p := by rw [Finset.mul_sum]
    _ ≤ 2 * L := mul_le_mul_of_nonneg_left hLength zero_le_two

/-- Variation of the smaller side is bounded by the absolute signed
change of either side. -/
theorem smaller_side_area_after_transport {total old new bound : ℝ}
    (h : |new - old| ≤ bound) :
    min old (total - old) - bound ≤ min new (total - new) := by
  obtain ⟨hbelow, habove⟩ := abs_le.mp h
  exact le_min (by linarith [min_le_left old (total - old)])
    (by linarith [min_le_right old (total - old)])

/-- Sum the signed area transports and bound their absolute sum by
the total interface length. -/
theorem smaller_side_area_after_straightening {Curve : Type*} [Fintype Curve]
    (length signedArea : Curve → ℝ) {total old new : ℝ}
    (htransport : new - old = ∑ c, signedArea c)
    (hcurve : ∀ c, |signedArea c| ≤ length c) :
    min old (total - old) - ∑ c, length c ≤ min new (total - new) := by
  apply smaller_side_area_after_transport
  rw [htransport]
  exact (Finset.abs_sum_le_sum_abs signedArea _).trans
    (Finset.sum_le_sum fun c _ => hcurve c)

end WP.Spectral.RelativeGeodesic
