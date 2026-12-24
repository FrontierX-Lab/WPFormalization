import Papers.WP.Proof.Local.GenuineCutModuli.OriginalCutChamberTransportBetween
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalCutWallSignsBetween
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkedChamberPhysicalSide

/-! The original marked cut-chamber equivalence between two cofinite
hyperbolic metrics intertwines their real deck actions. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 740000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.CutTree

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN

private theorem chamber_signs_commute_from_wall_signs
    (p q r s P Q R S T : Prop) (a b c d : Bool)
    (h₁ : q ↔ if a then ¬ p else p) (h₂ : r ↔ if b then ¬ p else p)
    (h₃ : s ↔ if c then ¬ q else q) (h₄ : s ↔ if d then ¬ r else r)
    (h₅ : Q ↔ if a then ¬ P else P) (h₆ : R ↔ if b then ¬ P else P)
    (h₇ : S ↔ if c then ¬ Q else Q) (h₈ : T ↔ if d then ¬ R else R) : T ↔ S := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp only [Bool.false_eq_true,ite_false,ite_true] at * <;> tauto

variable (Γ Λ : SurfaceGroup) {m : ℕ} (a : Fin m → PSLAxis Γ) (b : Fin m → PSLAxis Λ)
  (ha : IsSimpleCut Γ a) (hb : IsSimpleCut Λ b) (i₀ : Fin m)
  (f : Deck Γ ≃* Deck Λ) (hf : ∀ i, (b i).deck = f (a i).deck)

local notation "W" => originalTransportedWallEquiv Γ Λ a b ha hb f hf

/-- The marked permutation of actual upstairs cut chambers intertwines
both genuine original deck actions. -/
theorem originalTransportedChamberEquiv_equivariant
    (hArea : area Γ univ ≠ ⊤) (σ : LiftedWall Γ a → Bool)
    (hW : ∀ L M : LiftedWall Γ a, L ≠ M →
      (positiveOtherWall Λ b ((W) L) ((W) M) ↔ if σ L then ¬ positiveOtherWall Γ a L M else positiveOtherWall Γ a L M))
    (g : Deck Γ) (c : Vertex Γ a) :
    originalTransportedChamberEquiv Γ Λ a b ha hb i₀ W σ hW (componentAction Γ a g c) =
      componentAction Λ b (f g) (originalTransportedChamberEquiv Γ Λ a b ha hb i₀ W σ hW c) := by
  let E := originalTransportedChamberEquiv Γ Λ a b ha hb i₀ W σ hW
  have hMove := originalTransportedWallEquiv_moveWall Γ Λ a b ha hb f hf
  apply eq_chambers_of_positiveChamber Λ b
  intro K
  obtain ⟨L,rfl⟩ := (W).surjective K
  let M := moveWall Γ a g⁻¹ L
  have hM : moveWall Γ a g M = L := by
    apply Subtype.ext
    change (fun z : ℍ => (g : PSL2) • z) '' ((fun z : ℍ => ((g⁻¹ : Deck Γ) : PSL2) • z) '' L.val) = L.val
    rw [Set.image_image]
    simp only [Subgroup.coe_inv,smul_inv_smul,image_id']
  rw [← hM,hMove g M]
  obtain ⟨N,hN⟩ := exists_other_original_lifted_wall Γ a hArea M
  have hMoveNe : moveWall Γ a g M ≠ moveWall Γ a g N := by
    intro he
    apply hN
    apply Subtype.ext
    have he' := congrArg (fun Z : LiftedWall Γ a => (fun z : ℍ => ((g⁻¹ : Deck Γ) : PSL2) • z) '' Z.val) he
    simpa only [moveWall,Set.image_image,Subgroup.coe_inv,inv_smul_smul,image_id'] using he'
  obtain ⟨τ,hτ,hτ₀⟩ := exists_original_deck_wall_side_transport Γ a ha g M
  obtain ⟨τ',hτ',hτ₀'⟩ := exists_original_deck_wall_side_transport Λ b hb (f g) ((W) M)
  have hN' : (W) M ≠ (W) N := fun he => hN ((W).injective he)
  have hJ := hW (moveWall Γ a g M) (moveWall Γ a g N) hMoveNe
  rw [hMove g M,hMove g N] at hJ
  have hK := hW M N hN
  have hMK := hτ₀ N hN
  have hM'K' := hτ₀' ((W) N) hN'
  have hSign := originalTransportedChamberEquiv_positive Γ Λ a b ha hb i₀ W σ hW
  have hS := hSign c M
  have hT := hSign (componentAction Γ a g c) (moveWall Γ a g M)
  rw [hMove g M] at hT
  have hτc := hτ c
  have hτ'c := hτ' (E c)
  exact chamber_signs_commute_from_wall_signs _ _ _ _ _ _ _ _ _ _ _ _ _ hK hMK hM'K' hJ hS hτc hτ'c hT

include i₀ in
/-- Two actual simple geodesic cut families with matching literal marked
primitive words have an equivariant equivalence of their true upstairs
chambers and actual lifted wall incidences. -/
theorem exists_original_transported_chamber_equiv
    (hArea : area Γ univ ≠ ⊤) (F : ℍ ≃ₜ ℍ) (hF : IsotopicToIdentity F)
    (hAct : ∀ (g : Deck Γ) (z : ℍ), F ((g : PSL2) • z) = (f g : PSL2) • F z) :
    ∃ E : Vertex Γ a ≃ Vertex Λ b,
      (∀ (g : Deck Γ) (c : Vertex Γ a), E (componentAction Γ a g c) =
        componentAction Λ b (f g) (E c)) ∧
      (∀ (c : Vertex Γ a) (L : LiftedWall Γ a),
        L.val ⊆ frontier (componentRegion Γ a c) ↔
          ((W) L).val ⊆ frontier (componentRegion Λ b (E c))) := by
  obtain ⟨σ,hW⟩ := exists_original_transported_wall_sides Γ Λ a b ha hb f hf F hF hAct
  let E := originalTransportedChamberEquiv Γ Λ a b ha hb i₀ W σ hW
  refine ⟨E,originalTransportedChamberEquiv_equivariant Γ Λ a b ha hb i₀ f hf hArea σ hW,fun c L => ?_⟩
  refine ⟨originalTransportedChamberEquiv_frontier Γ Λ a b ha hb i₀ W σ hW c L,?_⟩
  intro hInc
  obtain ⟨d,hd,hSign⟩ := exists_chamber_with_positiveChamber_iff Γ a ha L (positiveChamber Γ a L c)
  have hd' := originalTransportedChamberEquiv_frontier Γ Λ a b ha hb i₀ W σ hW d L hd
  have he : E d = E c := by
    by_contra hne
    apply positiveChamber_ne_of_common_wall Λ b hb ((W) L) hne hd' hInc
    have hA := originalTransportedChamberEquiv_positive Γ Λ a b ha hb i₀ W σ hW d L
    have hB := originalTransportedChamberEquiv_positive Γ Λ a b ha hb i₀ W σ hW c L
    exact hA.trans ((show (if σ L then ¬ positiveChamber Γ a L d else positiveChamber Γ a L d) ↔
        (if σ L then ¬ positiveChamber Γ a L c else positiveChamber Γ a L c) from by
        cases σ L <;> simp [hSign]).trans hB.symm)
  rwa [← E.injective he]

end WP.V5.Local.CutTree
