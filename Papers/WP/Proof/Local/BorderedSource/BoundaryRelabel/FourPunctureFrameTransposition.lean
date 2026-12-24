import Papers.WP.Proof.Topology.PlanarFramedCuffTransport
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MarkedFourPunctureReplacement

/-! The actual changed 0,4 cuff gives a transposition of the two outer
finite model marks, fixing the middle mark and the omitted end. -/

noncomputable section
set_option autoImplicit false

open Set Metric Function Topology

namespace WP.V5.BoundaryRelabelProposal

open WP.Topology.PlanarMarkedJordanChange

/-- The original left partition and the actual replacement frame
admit a compactly supported comparison swapping the outer marks. -/
theorem four_puncture_frame_outer_transposition
    (E : ℂ ≃ₜ ℂ) (h₀ : ‖E.symm 0‖ < 1) (h₁ : ‖E.symm 1‖ < 1)
    (hN : 1 < ‖E.symm (-1)‖) :
    ∃ (H : ℂ ≃ₜ ℂ) (K : Set ℂ), IsCompact K ∧ EqOn H id Kᶜ ∧
      (∀ i : Fin 3, H (fourPunctureFiniteMark i) =
        fourPunctureFiniteMark (Equiv.swap 0 2 i)) ∧
      H '' leftFourPunctureCircle = E '' sphere (0:ℂ) 1 := by
  let p := fourPunctureFiniteMark
  let s : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  let q := p ∘ s
  have hA (i : Fin 3) : ‖leftCircleCoordinates.symm (p i)‖ ≠ 1 := by
    rw [show p i = fourPunctureFiniteMark i from rfl,leftCoordinates_mark]
    split <;> norm_num
  have hRead (i : Fin 3) : q i = if i = 0 then 1 else if i = 1 then 0 else -1 := by
    fin_cases i <;> simp [q,s,p,fourPunctureFiniteMark,Equiv.swap_apply_def]
  have hB (i : Fin 3) : ‖E.symm (q i)‖ ≠ 1 := by
    rw [hRead]
    fin_cases i <;> first
      | simpa using h₁.ne
      | simpa using h₀.ne
      | simpa using hN.ne'
  have hSide (i : Fin 3) :
      ‖leftCircleCoordinates.symm (p i)‖ < 1 ↔ ‖E.symm (q i)‖ < 1 := by
    rw [show p i = fourPunctureFiniteMark i from rfl,leftCoordinates_mark,hRead]
    fin_cases i <;> norm_num [h₁,h₀,hN.not_gt]
  obtain ⟨H,K,hK,hFix,hMarks,hCirc⟩ := exists_compactly_supported_framed_cuff_change
    leftCircleCoordinates E p q finiteMark_injective (finiteMark_injective.comp s.injective)
    hA hB hSide
  exact ⟨H,K,hK,hFix,hMarks,left_circle_eq_image ▸ hCirc⟩

#print axioms four_puncture_frame_outer_transposition

end WP.V5.BoundaryRelabelProposal
