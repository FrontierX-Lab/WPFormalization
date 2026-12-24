import Papers.WP.Proof.Tight.JointTightBridgeArc
import Papers.WP.Proof.Tight.JointTightBridgeDown

/-! The product defined by the two chosen wall lifts is short and has
a simple geodesic representative whenever it is axial. -/
noncomputable section
set_option autoImplicit false

namespace WP.V5.GenuineChildCut.TightBridgeProduct
open Set Function
open scoped UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CutTree
open WP.V5.Local.BasedCarrier WP.V5.Local.FN WP.V5.BoundaryRelabelProposal

variable {Γ : SurfaceGroup} {m : ℕ} (A : Fin m → PSLAxis Γ) (ha : IsSimpleCut Γ A)
  (c : Vertex Γ A)

include ha in
theorem product (E F : LiftedWall Γ A) (hd : ∀ d : Deck Γ, d • c = c → moveWall Γ A d E ≠ F)
    (a : ℝ → ℍ) (s : ℝ) (hi : Isometry a) (hs : 0 < s)
    (hx : a 0 ∈ E.val) (hy : a s ∈ F.val)
    (ho : ∀ t ∈ Ioo 0 s, a t ∈ CutTree.cutOpen Γ A)
    (ha' : InjOn (projection Γ ∘ a) (Ico 0 s))
    (hE : E.val ⊆ frontier (CutTree.componentRegion Γ A c))
    (hF : F.val ⊆ frontier (CutTree.componentRegion Γ A c))
    (u v : PSLAxis Γ) (hu : range u.axis = E.val) (hv : range v.axis = F.val) :
    ∃ e f : Deck Γ, (e = u.deck ∨ e = u.deck⁻¹) ∧ (f = v.deck ∨ f = v.deck⁻¹) ∧
      physicalLength ((f * e : Deck Γ) : PSL2) ≤ u.period + v.period + 2 * s ∧
      (IsAxial ((f * e : Deck Γ) : PSL2) → ∃ y : ActualSimpleOriginalCurve Γ,
        y.val.deck = f * e ∧
        ∀ i, Disjoint (pslAxisTrace Γ y.val) (pslAxisTrace Γ (A i)) ∨
          pslConjugateOrInverse y.val.deck (A i).deck) := by
  obtain ⟨e,f,he,hf,hb,hc,h⟩ :=
    TightBridgeArc.product A ha c E F hd a s hi hs hx hy ho ha' hE hF u v hu hv
  exact ⟨e,f,he,hf,hb,fun hax =>
    TightBridgeDown.descend A ha c (f * e) hc hax (h hax).1 (h hax).2⟩

end WP.V5.GenuineChildCut.TightBridgeProduct
end
