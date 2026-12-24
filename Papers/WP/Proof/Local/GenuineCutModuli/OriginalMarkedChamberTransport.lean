import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkedDeckSideTransport
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkedChamberEquivariance

/-! Arbitrary original oriented markings respecting the ordered curve
classes act on the literal cut tree and its genuine lifted wall incidence. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.CutTree

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN

/-- The original marking yields an equivariant equivalence of the actual
upstairs complementary chambers, retaining the literal wall incidence. -/
theorem exists_original_marked_chamber_transport
    (Γ : SurfaceGroup) {m : ℕ} (cut : Fin m → PSLAxis Γ)
    (hs : IsSimpleCut Γ cut) (i₀ : Fin m)
    (f : MulAut (Deck Γ)) (δ : Fin m → Deck Γ) (ε : Fin m → Bool)
    (hf : ∀ i, f (cut i).deck = δ i * (if ε i then (cut i).deck⁻¹ else (cut i).deck) * (δ i)⁻¹)
    (F : ℍ ≃ₜ ℍ) (hF : IsotopicToIdentity F)
    (hAct : ∀ (g : Deck Γ) (z : ℍ), F ((g : PSL2) • z) = (f g : PSL2) • F z) :
    ∃ E : Vertex Γ cut ≃ Vertex Γ cut,
      (∀ (g : Deck Γ) (c : Vertex Γ cut), E (componentAction Γ cut g c) =
        componentAction Γ cut (f g) (E c)) ∧
      (∀ (c : Vertex Γ cut) (L : LiftedWall Γ cut),
        L.val ⊆ frontier (componentRegion Γ cut c) ↔
          (markedLiftedWallEquiv Γ cut hs f δ ε hf L).val ⊆ frontier (componentRegion Γ cut (E c))) := by
  let W := markedLiftedWallEquiv Γ cut hs f δ ε hf
  let hIncident := exists_incident_lifted_wall Γ cut hs i₀
  obtain ⟨σ,hW⟩ := exists_original_marked_wall_sides Γ cut hs f δ ε hf F hF hAct
  let E := signedLiftedWallChamberEquiv Γ cut hs hIncident W σ hW
  refine ⟨E,fun g c => ?_,fun c L => ?_⟩
  · exact signedLiftedWallChamberEquiv_equivariant_of_deck_sides Γ cut hs hIncident f W σ hW
      (markedLiftedWallEquiv_moveWall Γ cut hs f δ ε hf) (exists_original_deck_wall_side_transport Γ cut hs) g c
  · refine ⟨signedLiftedWallChamberEquiv_frontier Γ cut hs hIncident W σ hW c L,?_⟩
    intro hInc
    obtain ⟨d,hd,hSign⟩ := exists_chamber_with_positiveChamber_iff Γ cut hs L (positiveChamber Γ cut L c)
    have hd' := signedLiftedWallChamberEquiv_frontier Γ cut hs hIncident W σ hW d L hd
    have he : E d = E c := by
      by_contra hne
      apply positiveChamber_ne_of_common_wall Γ cut hs (W L) hne hd' hInc
      have hA := signedLiftedWallChamberEquiv_positive Γ cut hs hIncident W σ hW d L
      have hB := signedLiftedWallChamberEquiv_positive Γ cut hs hIncident W σ hW c L
      exact hA.trans ((show (if σ L then ¬ positiveChamber Γ cut L d else positiveChamber Γ cut L d) ↔
          (if σ L then ¬ positiveChamber Γ cut L c else positiveChamber Γ cut L c) from by
          cases σ L <;> simp [hSign]).trans hB.symm)
    rwa [← E.injective he]

end WP.V5.Local.CutTree
