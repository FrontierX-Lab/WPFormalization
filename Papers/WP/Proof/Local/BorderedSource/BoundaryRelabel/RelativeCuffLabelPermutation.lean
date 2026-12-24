import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.NormalizedRelativeCuffMarking
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Basic

/-! The actual bounded cusp partitions of equal size can be matched
by finite end labels while fixing the distinguished end at infinity. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Spectral.ActualCuspCountProof WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph)
open WP.External.ShortComplementaryRegionGeometry

/-- Equally many selected finite labels admit a permutation carrying
the selected labels to the selected labels and the rest to the rest. -/
theorem exists_label_permutation_of_equal_partition_size {n : ℕ}
    (A B : Set (Fin n)) [Fintype A] [Fintype B]
    (hCard : Fintype.card A = Fintype.card B) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, i ∈ A ↔ σ i ∈ B := by
  classical
  have hA := Fintype.card_congr (Equiv.Set.sumCompl A)
  have hB := Fintype.card_congr (Equiv.Set.sumCompl B)
  simp only [Fintype.card_sum] at hA hB
  let e := Fintype.equivOfCardEq hCard
  have hCompl : Fintype.card (Aᶜ : Set (Fin n)) = Fintype.card (Bᶜ : Set (Fin n)) := by omega
  let e' := Fintype.equivOfCardEq hCompl
  let σ := (Equiv.Set.sumCompl A).symm.trans ((Equiv.sumCongr e e').trans (Equiv.Set.sumCompl B))
  refine ⟨σ,fun i => ?_⟩
  by_cases hi : i ∈ A
  · apply iff_of_true hi
    have he : σ i = (e ⟨i,hi⟩).val := by
      change Equiv.Set.sumCompl B (Equiv.sumCongr e e' ((Equiv.Set.sumCompl A).symm i)) = _
      rw [Equiv.Set.sumCompl_symm_apply_of_mem hi]
      rfl
    exact he.symm ▸ (e ⟨i,hi⟩).property
  · apply iff_of_false hi
    have he : σ i = (e' ⟨i,hi⟩).val := by
      change Equiv.Set.sumCompl B (Equiv.sumCongr e e' ((Equiv.Set.sumCompl A).symm i)) = _
      rw [Equiv.Set.sumCompl_symm_apply_of_notMem hi]
      rfl
    exact he.symm ▸ (e' ⟨i,hi⟩).property

/-- An arbitrary finite reordering before the root extends to the literal
original indices and fixes the last one. -/
theorem exists_label_permutation_fixing_last {n : ℕ} (σ₀ : Equiv.Perm (Fin n)) :
    ∃ σ : Equiv.Perm (Fin (n+1)), σ (Fin.last n) = Fin.last n ∧
      ∀ i, σ i.castSucc = (σ₀ i).castSucc := by
  let e : Fin n ⊕ Fin 1 ≃ Fin (n+1) := finSumFinEquiv
  let σ := e.symm.trans ((Equiv.sumCongr σ₀ (Equiv.refl (Fin 1))).trans e)
  have hLast : e (Sum.inr 0) = Fin.last n := by
    apply Fin.ext
    change n + 0 = n
    exact Nat.add_zero n
  refine ⟨σ,?_,fun i => ?_⟩
  · rw [←hLast]
    change e (Equiv.sumCongr σ₀ (Equiv.refl (Fin 1)) (e.symm (e (Sum.inr 0)))) = _
    rw [e.symm_apply_apply]
    rfl
  · have h (j : Fin n) : e (Sum.inl j) = j.castSucc := rfl
    rw [←h i,←h (σ₀ i)]
    change e (Equiv.sumCongr σ₀ (Equiv.refl (Fin 1)) (e.symm (e (Sum.inl i)))) = _
    rw [e.symm_apply_apply]
    rfl

variable {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val (n+1))
  (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

local notation "Q" => FilledPoint l.group
local notation "root" => newPoint l.group (peripheralCuspClassEquiv R.val l P (Fin.last n))
local notation "T" => {p : Q // p ≠ root}
local notation "mark[" D ";" i "]" => D (labelInPlane P l i)

/-- Equal actual bounded end counts suffice to identify the cuff with a
genuine oriented, based marked change of the finite external labels. -/
theorem original_normalized_cuff_relabelling_of_equal_bounded_end_count
    (D : T ≃ₜ ℂ) (a b : PSLAxis R.val) (U : CutSides a) (V : CutSides b)
    (hb : InjOn (projection R.val ∘ b.axis) (Ico 0 b.period))
    (A : DiskBoundedBy (referenceAxisPlaneLoop P l (liftHomeomorph R.val l) D a))
    (B : DiskBoundedBy (referenceAxisPlaneLoop P l (liftHomeomorph R.val l) D b))
    (hCount : Nat.card {i : Fin n // mark[D;i] ∈ interior (range A.map)} =
      Nat.card {i : Fin n // mark[D;i] ∈ interior (range B.map)}) :
    ∃ (σ : Equiv.Perm (Fin (n+1))) (r : PeripheralRelabelling P σ) (s : ℤ),
      σ (Fin.last n) = Fin.last n ∧ (s = 1 ∨ s = -1) ∧ r.deck a.deck = b.deck^s ∧
      (((componentStabilizer a U.left).map r.deck.toMonoidHom = componentStabilizer b V.left ∧
        (componentStabilizer a U.right).map r.deck.toMonoidHom = componentStabilizer b V.right) ∨
      ((componentStabilizer a U.left).map r.deck.toMonoidHom = componentStabilizer b V.right ∧
        (componentStabilizer a U.right).map r.deck.toMonoidHom = componentStabilizer b V.left)) := by
  classical
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at hCount
  obtain ⟨σ₀,hσ₀⟩ := exists_label_permutation_of_equal_partition_size
    {i : Fin n | mark[D;i] ∈ interior (range A.map)}
    {i : Fin n | mark[D;i] ∈ interior (range B.map)} hCount
  obtain ⟨σ,hRoot,hFinite⟩ := exists_label_permutation_fixing_last σ₀
  obtain ⟨r,s,hs,hCuff,hSides⟩ := original_normalized_cuff_relabelling_of_marked_partitions
    P l D a b U V hb σ₀ σ hRoot hFinite A B hσ₀
  exact ⟨σ,r,s,hRoot,hs,hCuff,hSides⟩

#print axioms exists_label_permutation_of_equal_partition_size
#print axioms exists_label_permutation_fixing_last
#print axioms original_normalized_cuff_relabelling_of_equal_bounded_end_count

end WP.V5.BoundaryRelabelProposal
