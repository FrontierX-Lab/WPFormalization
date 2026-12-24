import Papers.WP.Proof.Local.GenuineCutModuli.OriginalCutMarkedEquivarianceBetween
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalCutNativeComponentsBetween

/-! Restrict the stock cofinite marking to the full internal cut of a
child. The target may be its true complete surface with funnels. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.CutTree

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint

variable (Γ Λ : SurfaceGroup) {m : ℕ} (a : Fin m → PSLAxis Γ) (b : Fin m → PSLAxis Λ)
  (ha : IsSimpleCut Γ a) (hb : IsSimpleCut Λ b)

/-- Transfer the actual fine chambers of the stock cofinite surface
through the given geometric marking, including empty internal cuts. -/
theorem exists_original_relative_fine_chamber_transport
    (f : Deck Γ ≃* Deck Λ) (hDeck : ∀ i, (b i).deck = f (a i).deck)
    (hArea : area Γ univ ≠ ⊤) (L : ℍ ≃ₜ ℍ) (hL : IsotopicToIdentity L)
    (hAct : ∀ (d : Deck Γ) (z : ℍ), L ((d : PSL2) • z) = (f d : PSL2) • L z) :
    ∃ C : Vertex Γ a ≃ Vertex Λ b,
      (∀ (d : Deck Γ) (c : Vertex Γ a), C (componentAction Γ a d c) = componentAction Λ b (f d) (C c)) ∧
      (∀ (c : Vertex Γ a) (M : LiftedWall Γ a),
        M.val ⊆ frontier (componentRegion Γ a c) ↔
          (originalTransportedWallEquiv Γ Λ a b ha hb f hDeck M).val ⊆ frontier (componentRegion Λ b (C c))) := by
  by_cases h : Nonempty (Fin m)
  · exact exists_original_transported_chamber_equiv Γ Λ a b ha hb h.some f hDeck hArea L hL hAct
  have hFin (i : Fin m) : False := h ⟨i⟩
  have hNoCutOpen (G : SurfaceGroup) (c : Fin m → PSLAxis G) : CutTree.cutOpen G c = univ := by
    apply Set.eq_univ_of_forall
    intro z
    change projection G z ∉ ⋃ i, pslAxisTrace G (c i)
    intro hz
    obtain ⟨i,_⟩ := mem_iUnion.mp hz
    exact hFin i
  have hSub (G : SurfaceGroup) (c : Fin m → PSLAxis G) (x y : Vertex G c) : x = y := by
    apply eq_chambers_of_positiveChamber G c
    intro M
    obtain ⟨i,_,_⟩ := M.property
    exact (hFin i).elim
  let v : Vertex Λ b := .mk ⟨UpperHalfPlane.I, (hNoCutOpen Λ b).symm ▸ mem_univ _⟩
  let u : Vertex Γ a := .mk ⟨UpperHalfPlane.I, (hNoCutOpen Γ a).symm ▸ mem_univ _⟩
  let C : Vertex Γ a ≃ Vertex Λ b :=
    Equiv.ofBijective (fun _ => v) ⟨fun _ _ _ => hSub Γ a _ _,fun y => ⟨u,hSub Λ b _ y⟩⟩
  refine ⟨C,fun _ _ => hSub Λ b _ _,fun _ M => ?_⟩
  obtain ⟨i,_,_⟩ := M.property
  exact (hFin i).elim

end WP.V5.Local.CutTree
