import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.FourCuspChangedWaistMeasure
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualSameChamberSwapOriginalMeasure

/-! The actual two same-pants exchanges and one crossed exchange
generate all boundary permutations of the original four-ended type. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

universe u v w
open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.Representation
open WP.V5.Local.Joint WP.V5.Local.Statements WP.V5.Local.BorderedWP
open WP.V5.Local.MarkedReference
open WP.V5.Stage1.CoherentLift

private theorem four_end_permutation_of_three_actual_swaps
    (A : Equiv.Perm (Fin 4) → Prop) (h₀ : A 1)
    (hMul : ∀ α β, A α → A β → A (α*β))
    (h01 : A (Equiv.swap 0 1)) (h02 : A (Equiv.swap 0 2)) (h23 : A (Equiv.swap 2 3)) :
    ∀ σ, A σ := by
  have h12 : A (Equiv.swap 1 2) := by
    rw [show Equiv.swap (1 : Fin 4) 2 = Equiv.swap 0 1 * Equiv.swap 0 2 * Equiv.swap 0 1 by
      ext j
      fin_cases j <;> decide]
    exact hMul _ _ (hMul _ _ h01 h02) h01
  have h03 : A (Equiv.swap 0 3) := by
    rw [show Equiv.swap (0 : Fin 4) 3 = Equiv.swap 2 3 * Equiv.swap 0 2 * Equiv.swap 2 3 by
      ext j
      fin_cases j <;> decide]
    exact hMul _ _ (hMul _ _ h23 h02) h23
  have h13 : A (Equiv.swap 1 3) := by
    rw [show Equiv.swap (1 : Fin 4) 3 = Equiv.swap 0 1 * Equiv.swap 0 3 * Equiv.swap 0 1 by
      ext j
      fin_cases j <;> decide]
    exact hMul _ _ (hMul _ _ h01 h03) h01
  have hSwaps (i j : Fin 4) : A (Equiv.swap i j) := by
    fin_cases i <;> fin_cases j
    · rw [Equiv.swap_self]; exact h₀
    · exact h01
    · exact h02
    · exact h03
    · rw [Equiv.swap_comm]; exact h01
    · rw [Equiv.swap_self]; exact h₀
    · exact h12
    · exact h13
    · rw [Equiv.swap_comm]; exact h02
    · rw [Equiv.swap_comm]; exact h12
    · rw [Equiv.swap_self]; exact h₀
    · exact h23
    · rw [Equiv.swap_comm]; exact h03
    · rw [Equiv.swap_comm]; exact h13
    · rw [Equiv.swap_comm]; exact h23
    · rw [Equiv.swap_self]; exact h₀
  intro σ
  induction σ using Equiv.Perm.swap_induction_on' with
  | one => exact h₀
  | mul_swap σ i j hne ih => exact hMul _ _ ih (hSwaps i j)

/-- Every permutation on the actual original four-ended type preserves
the mixed WP slice and the represented PSL image up to conjugacy. -/
theorem original_stable_boundary_relabel_four_ended
    {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
    {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
    {hc : CompleteAmbient A} {B : SourceBundle A hc}
    (W : ClassicalWPSource B) (S : ClassicalBorderedSlices W) (hs : WP.Stable 0 4) :
    StableBoundaryRelabelTarget W S 0 4 hs := by
  classical
  let C := W.typeData 0 4 hs
  let lExist := WP.V5.Stage1.CoherentLift.Classical.exists_real_lifting_hom
    (Deck C.reference.val) C.reference.val.property.2
  obtain ⟨m,hm⟩ := lExist
  let l : SL2Lift (Deck C.reference.val) := liftFromHom (Deck C.reference.val) m hm
  let _ : IsCancelSMul (Deck C.reference.val) ℍ :=
    native_free_of_torsionFree (Deck C.reference.val) C.reference.val.property.2
  let _ : DiscreteTopology l.group := lift_discrete (Deck C.reference.val) l
  let _ : IsCancelSMul l.group ℍ := lift_free (Deck C.reference.val) l
  let i : Fin (pantsDimension 0 4) := ⟨0,by decide⟩
  obtain ⟨j,r,h01,h23,h02⟩ := original_four_cusp_crossed_transposition_marked_measure
    C.referencePeripheral l C.pants i
  let J := (S.typeSource 0 4 hs).family
  let T (σ : Equiv.Perm (Fin 4)) := ∀ (L : Fin 4 → ℝ) (hL : ∀ k, 0 ≤ L k),
    BoundaryRelabelBetween W S 0 4 hs L (L ∘ σ) hL (fun k => hL (σ k))
  have hId : T 1 := fun L hL =>
    stable_boundary_relabel_of_fixed_length_tuple W S 0 4 hs L L hL hL rfl
  have hMul (σ τ : Equiv.Perm (Fin 4)) (hσ : T σ) (hτ : T τ) : T (σ*τ) := by
    intro L hL
    exact boundaryRelabelBetween_trans W S 0 4 hs (hσ L hL) (hτ (L ∘ σ) (fun k => hL (σ k)))
  have hLeft : T (Equiv.swap (j 0) (j 1)) := fun L hL =>
    original_stable_boundary_transposition_same_pants W S 0 4 hs l (j 0) (j 1)
      (j.injective.ne (by decide)) i h01 L hL
  have hRight : T (Equiv.swap (j 2) (j 3)) := fun L hL =>
    original_stable_boundary_transposition_same_pants W S 0 4 hs l (j 2) (j 3)
      (j.injective.ne (by decide)) i h23 L hL
  have hCross : T (Equiv.swap (j 0) (j 2)) := by
    intro L hL
    exact stable_boundary_relabel_of_marked_transport W S 0 4 hs L hL _ r
      (h02 L (J.coordinates L hL) (J.coordinates _ (fun k => hL (Equiv.swap (j 0) (j 2) k))))
  let U (σ : Equiv.Perm (Fin 4)) := T ((j.symm.trans σ).trans j)
  have hU₀ : U 1 := by
    change T ((j.symm.trans (1 : Equiv.Perm (Fin 4))).trans j)
    rw [show (j.symm.trans (1 : Equiv.Perm (Fin 4))).trans j = 1 by
      apply Equiv.ext
      intro k
      change j (j.symm k) = k
      exact j.apply_symm_apply k]
    exact hId
  have hUMul (σ τ : Equiv.Perm (Fin 4)) (hσ : U σ) (hτ : U τ) : U (σ*τ) := by
    change T ((j.symm.trans (σ*τ)).trans j)
    rw [show (j.symm.trans (σ*τ)).trans j = ((j.symm.trans σ).trans j)*((j.symm.trans τ).trans j) by
      ext k
      simp only [Equiv.trans_apply,Equiv.Perm.mul_apply,Equiv.symm_apply_apply]]
    exact hMul _ _ hσ hτ
  have hU01 : U (Equiv.swap 0 1) := by
    change T ((j.symm.trans (Equiv.swap 0 1)).trans j)
    rwa [Equiv.symm_trans_swap_trans]
  have hU02 : U (Equiv.swap 0 2) := by
    change T ((j.symm.trans (Equiv.swap 0 2)).trans j)
    rwa [Equiv.symm_trans_swap_trans]
  have hU23 : U (Equiv.swap 2 3) := by
    change T ((j.symm.trans (Equiv.swap 2 3)).trans j)
    rwa [Equiv.symm_trans_swap_trans]
  intro L hL σ
  have hFamily : T σ := by
    have h := four_end_permutation_of_three_actual_swaps U hU₀ hUMul hU01 hU02 hU23
      ((j.trans σ).trans j.symm)
    change T ((j.symm.trans ((j.trans σ).trans j.symm)).trans j) at h
    rw [show (j.symm.trans ((j.trans σ).trans j.symm)).trans j = σ by
      ext k
      simp only [Equiv.trans_apply,Equiv.apply_symm_apply]] at h
    exact h
  exact hFamily L hL

#print axioms original_stable_boundary_relabel_four_ended

end WP.V5.BoundaryRelabelProposal
