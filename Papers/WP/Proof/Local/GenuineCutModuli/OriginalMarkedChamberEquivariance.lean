import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkedWallSides
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkedWallPermutation

/-! Equivariance of the exact chamber permutation follows from equivariance
and strict side transport for genuine walls. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 680000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.CutTree

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint

variable (Γ : SurfaceGroup) {m : ℕ} (cut : Fin m → PSLAxis Γ)
  (hs : IsSimpleCut Γ cut)
  (hIncident : ∀ c : Vertex Γ cut, ∃ L : LiftedWall Γ cut,
    L.val ⊆ frontier (componentRegion Γ cut c))
  (f : MulAut (Deck Γ)) (W : LiftedWall Γ cut ≃ LiftedWall Γ cut) (σ : LiftedWall Γ cut → Bool)
  (hW : ∀ (L M : LiftedWall Γ cut), L ≠ M →
    (positiveOtherWall Γ cut (W L) (W M) ↔
      if σ L then ¬ positiveOtherWall Γ cut L M else positiveOtherWall Γ cut L M))
  (hMove : ∀ g L, W (moveWall Γ cut g L) = moveWall Γ cut (f g) (W L))

/-- The positive side of an unchanged actual wall is stable under its
own physical deck stabilizer. -/
theorem positiveChamber_moveWall_fixed (g : Deck Γ) (L : LiftedWall Γ cut)
    (hL : moveWall Γ cut g L = L) (c : Vertex Γ cut) :
    (positiveChamber Γ cut L (componentAction Γ cut g c) ↔ positiveChamber Γ cut L c) := by
  rw [show positiveChamber Γ cut L (componentAction Γ cut g c) ↔
      ∃ x ∈ (fun z : ℍ => (g : PSL2) • z) '' componentRegion Γ cut c,
        0 < wallValue Γ cut L x by unfold positiveChamber; rw [componentRegion_move]]
  rw [positiveChamber]
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,hx'⟩
    have hOff (he : x ∈ L.val) : False :=
      ((mem_cutOpen_iff_wallValue Γ cut x).mp hx.1 L) ((wallValue_eq_zero_iff Γ cut L x).mpr he)
    exact ⟨x,hx,(wall_stabilizer_preserves_sign Γ cut L g
      ((mem_wallStabilizer_iff_move Γ cut L g).mpr hL) hOff).mp hx'⟩
  · rintro ⟨x,hx,hx'⟩
    have hOff (he : x ∈ L.val) : False :=
      ((mem_cutOpen_iff_wallValue Γ cut x).mp hx.1 L) ((wallValue_eq_zero_iff Γ cut L x).mpr he)
    exact ⟨(g : PSL2) • x,mem_image_of_mem _ hx,(wall_stabilizer_preserves_sign Γ cut L g
      ((mem_wallStabilizer_iff_move Γ cut L g).mpr hL) hOff).mpr hx'⟩

private theorem flip_commutes_from_one_witness
    (p q r s P Q R S T : Prop) (a b c d : Bool)
    (h₁ : q ↔ if a then ¬ p else p)
    (h₂ : r ↔ if b then ¬ p else p)
    (h₃ : s ↔ if c then ¬ q else q)
    (h₄ : s ↔ if d then ¬ r else r)
    (h₅ : Q ↔ if a then ¬ P else P)
    (h₆ : R ↔ if b then ¬ P else P)
    (h₇ : S ↔ if c then ¬ Q else Q)
    (h₈ : T ↔ if d then ¬ R else R) : T ↔ S := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp only [Bool.false_eq_true,ite_false,ite_true] at * <;> tauto

include hMove in
/-- The original chambers are transported equivariantly once the physical
side choices of individual deck translates are read in the same frames. -/
theorem signedLiftedWallChamberEquiv_equivariant_of_deck_sides
    (hDeck : ∀ (g : Deck Γ) (L : LiftedWall Γ cut), ∃ τ : Bool,
      (∀ c : Vertex Γ cut,
        positiveChamber Γ cut (moveWall Γ cut g L) (componentAction Γ cut g c) ↔
          if τ then ¬ positiveChamber Γ cut L c else positiveChamber Γ cut L c) ∧
      (∀ M : LiftedWall Γ cut, L ≠ M →
        (positiveOtherWall Γ cut (moveWall Γ cut g L) (moveWall Γ cut g M) ↔
          if τ then ¬ positiveOtherWall Γ cut L M else positiveOtherWall Γ cut L M)))
    (g : Deck Γ) (c : Vertex Γ cut) :
    signedLiftedWallChamberEquiv Γ cut hs hIncident W σ hW (componentAction Γ cut g c) =
      componentAction Γ cut (f g) (signedLiftedWallChamberEquiv Γ cut hs hIncident W σ hW c) := by
  let E := signedLiftedWallChamberEquiv Γ cut hs hIncident W σ hW
  apply eq_chambers_of_positiveChamber Γ cut
  intro K
  obtain ⟨L,rfl⟩ := W.surjective K
  let M := moveWall Γ cut g⁻¹ L
  have hM : moveWall Γ cut g M = L := by
    apply Subtype.ext
    change (fun z : ℍ => (g : PSL2) • z) '' ((fun z : ℍ => ((g⁻¹ : Deck Γ) : PSL2) • z) '' L.val) = L.val
    rw [Set.image_image]
    simp only [Subgroup.coe_inv,smul_inv_smul,image_id']
  rw [← hM,hMove]
  have hSign := signedLiftedWallChamberEquiv_positive Γ cut hs hIncident W σ hW
  by_cases h : ∃ N : LiftedWall Γ cut, M ≠ N
  · obtain ⟨N,hN⟩ := h
    have hMoveNe : moveWall Γ cut g M ≠ moveWall Γ cut g N := by
      intro he
      apply hN
      apply Subtype.ext
      have he' := congrArg (fun Z : LiftedWall Γ cut => (fun z : ℍ => ((g⁻¹ : Deck Γ) : PSL2) • z) '' Z.val) he
      simpa only [moveWall,Set.image_image,Subgroup.coe_inv,inv_smul_smul,image_id'] using he'
    obtain ⟨τ,hτ,hτ₀⟩ := hDeck g M
    obtain ⟨τ',hτ',hτ₀'⟩ := hDeck (f g) (W M)
    have hN' : W M ≠ W N := fun he => hN (W.injective he)
    have hJ := hW (moveWall Γ cut g M) (moveWall Γ cut g N) hMoveNe
    rw [hMove g M,hMove g N] at hJ
    have hK := hW M N hN
    have hMK := hτ₀ N hN
    have hM'K' := hτ₀' (W N) hN'
    have hS := hSign c M
    have hT := hSign (componentAction Γ cut g c) (moveWall Γ cut g M)
    rw [hMove g M] at hT
    have hτc := hτ c
    have hτ'c := hτ' (E c)
    exact flip_commutes_from_one_witness _ _ _ _ _ _ _ _ _ _ _ _ _ hK hMK hM'K' hJ hS hτc hτ'c hT
  · have hFix : moveWall Γ cut g M = M := by
      by_contra hn
      exact h ⟨_,fun he => hn he.symm⟩
    have hFix' : moveWall Γ cut (f g) (W M) = W M := by rw [← hMove,hFix]
    rw [hFix']
    have hS := hSign c M
    have hT := hSign (componentAction Γ cut g c) M
    have ha := positiveChamber_moveWall_fixed Γ cut g M hFix c
    have hb := positiveChamber_moveWall_fixed Γ cut (f g) (W M) hFix' (E c)
    have he : (if σ M then ¬ positiveChamber Γ cut M (componentAction Γ cut g c)
        else positiveChamber Γ cut M (componentAction Γ cut g c)) ↔ positiveChamber Γ cut (W M) (E c) := by
      cases hσ : σ M <;> simpa [hσ,ha] using hS.symm
    exact hT.trans (he.trans hb.symm)

end WP.V5.Local.CutTree
