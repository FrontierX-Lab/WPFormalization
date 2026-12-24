import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkedWallSides
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalCutWallTransportBetween

/-! A signed comparison of actual lifted walls in two marked surfaces
extends to their genuine upstream cut chambers. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 710000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.CutTree

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint

variable (Γ Λ : SurfaceGroup) {m : ℕ} (a : Fin m → PSLAxis Γ) (b : Fin m → PSLAxis Λ)
  (ha : IsSimpleCut Γ a) (hb : IsSimpleCut Λ b) (i₀ : Fin m)
  (W : LiftedWall Γ a ≃ LiftedWall Λ b) (σ : LiftedWall Γ a → Bool)
  (hW : ∀ L N : LiftedWall Γ a, L ≠ N →
    (positiveOtherWall Λ b (W L) (W N) ↔
      if σ L then ¬ positiveOtherWall Γ a L N else positiveOtherWall Γ a L N))

include ha hb i₀ hW in
private theorem exists_transported_signed_chamber (c : Vertex Γ a) : ∃ d : Vertex Λ b,
    ∀ L : LiftedWall Γ a, positiveChamber Λ b (W L) d ↔
      if σ L then ¬ positiveChamber Γ a L c else positiveChamber Γ a L c := by
  obtain ⟨M,hM⟩ := exists_incident_lifted_wall Γ a ha i₀ c
  obtain ⟨d,hd,hEq⟩ := exists_chamber_with_positiveChamber_iff Λ b hb (W M)
    (if σ M then ¬ positiveChamber Γ a M c else positiveChamber Γ a M c)
  refine ⟨d,fun L => ?_⟩
  by_cases h : L = M
  · subst L
    exact hEq
  · have hL := positiveChamber_iff_positiveOtherWall Γ a ha h hM
    have hT := positiveChamber_iff_positiveOtherWall Λ b hb (fun he => h (W.injective he)) hd
    exact hT.trans ((hW L M h).trans (by cases σ L <;> simp [hL]))

/-- The original actual chambers are determined by the transported
signed walls, including their exact signs in the two metrics. -/
def originalTransportedChamberEquiv : Vertex Γ a ≃ Vertex Λ b := by
  let F (c : Vertex Γ a) := (exists_transported_signed_chamber Γ Λ a b ha hb i₀ W σ hW c).choose
  refine Equiv.ofBijective F ⟨?_,?_⟩
  · intro c d h
    apply eq_chambers_of_positiveChamber Γ a
    intro L
    have hc := (exists_transported_signed_chamber Γ Λ a b ha hb i₀ W σ hW c).choose_spec L
    have hd := (exists_transported_signed_chamber Γ Λ a b ha hb i₀ W σ hW d).choose_spec L
    have he : positiveChamber Λ b (W L) (F c) ↔ positiveChamber Λ b (W L) (F d) := h ▸ Iff.rfl
    have hI := hc.symm.trans (he.trans hd)
    cases hσ : σ L
    · simpa [hσ] using hI
    · have hn : ¬ positiveChamber Γ a L c ↔ ¬ positiveChamber Γ a L d := by
        simpa [hσ] using hI
      exact not_iff_not.mp hn
  · intro d
    have hW' (L M : LiftedWall Λ b) (h : L ≠ M) :
        positiveOtherWall Γ a (W.symm L) (W.symm M) ↔
          if σ (W.symm L) then ¬ positiveOtherWall Λ b L M else positiveOtherWall Λ b L M := by
      have he := hW (W.symm L) (W.symm M) (fun he => h (W.symm.injective he))
      cases hσ : σ (W.symm L)
      · simpa [hσ] using he.symm
      · have hN : positiveOtherWall Λ b L M ↔ ¬ positiveOtherWall Γ a (W.symm L) (W.symm M) := by
          simpa [hσ] using he
        simpa [hσ] using (not_congr hN).symm
    obtain ⟨c,hc⟩ := exists_transported_signed_chamber Λ Γ b a hb ha i₀ W.symm (fun L => σ (W.symm L)) hW' d
    refine ⟨c,eq_chambers_of_positiveChamber Λ b (fun L => ?_)⟩
    have he := (exists_transported_signed_chamber Γ Λ a b ha hb i₀ W σ hW c).choose_spec (W.symm L)
    have he' : positiveChamber Λ b L (F c) ↔
        if σ (W.symm L) then ¬ positiveChamber Γ a (W.symm L) c else positiveChamber Γ a (W.symm L) c := by
      simpa only [Equiv.apply_symm_apply] using he
    cases hσ : σ (W.symm L)
    · exact (by simpa [hσ] using he' : positiveChamber Λ b L (F c) ↔
        positiveChamber Γ a (W.symm L) c).trans (by simpa [hσ] using hc L)
    · have hneg : positiveChamber Λ b L (F c) ↔ ¬ positiveChamber Γ a (W.symm L) c := by
        simpa [hσ] using he'
      have hneg' : positiveChamber Γ a (W.symm L) c ↔ ¬ positiveChamber Λ b L d := by
        simpa [hσ] using hc L
      exact hneg.trans ((not_congr hneg').trans not_not)

/-- The transported actual chamber satisfies its complete prescribed
strict side profile. -/
theorem originalTransportedChamberEquiv_positive (c : Vertex Γ a) (L : LiftedWall Γ a) :
    positiveChamber Λ b (W L) (originalTransportedChamberEquiv Γ Λ a b ha hb i₀ W σ hW c) ↔
      if σ L then ¬ positiveChamber Γ a L c else positiveChamber Γ a L c :=
  (exists_transported_signed_chamber Γ Λ a b ha hb i₀ W σ hW c).choose_spec L

/-- Every actual incident lifted wall remains incident to the original
transported chamber. -/
theorem originalTransportedChamberEquiv_frontier (c : Vertex Γ a) (M : LiftedWall Γ a)
    (hM : M.val ⊆ frontier (componentRegion Γ a c)) :
    (W M).val ⊆ frontier (componentRegion Λ b (originalTransportedChamberEquiv Γ Λ a b ha hb i₀ W σ hW c)) := by
  obtain ⟨d,hd,hEq⟩ := exists_chamber_with_positiveChamber_iff Λ b hb (W M)
    (if σ M then ¬ positiveChamber Γ a M c else positiveChamber Γ a M c)
  have h : originalTransportedChamberEquiv Γ Λ a b ha hb i₀ W σ hW c = d := by
    apply eq_chambers_of_positiveChamber Λ b
    intro N
    obtain ⟨L,rfl⟩ := W.surjective N
    have hSign := originalTransportedChamberEquiv_positive Γ Λ a b ha hb i₀ W σ hW c L
    apply hSign.trans
    by_cases hL : L = M
    · subst L
      exact hEq.symm
    · have hS := positiveChamber_iff_positiveOtherWall Γ a ha hL hM
      have hT := positiveChamber_iff_positiveOtherWall Λ b hb (fun he => hL (W.injective he)) hd
      exact (show (if σ L then ¬ positiveChamber Γ a L c else positiveChamber Γ a L c) ↔
        (if σ L then ¬ positiveOtherWall Γ a L M else positiveOtherWall Γ a L M) by
          cases σ L <;> simp [hS]).trans ((hW L M hL).symm.trans hT.symm)
  exact h.symm ▸ hd

end WP.V5.Local.CutTree
