import Papers.WP.Proof.Combinatorics.ProfileCover.OrbitCover

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical
namespace WP.V5.Stage1.ProfileAggregate
open WP.External WP.Critical WP.V5.Stage1.RootedGenus WP.V5.Stage1.RootedProfile
open WP.V5.Stage1.ProfileCover WP.V5.Stage1.CarrierCut
variable {r q : ℕ}

/-- Exact original source exponent of a fixed finite profile. -/
def sourceExponent (S : CutSkeleton r q) (U : Finset (Fin q)) (h : Fin q → ℕ)
    (p : ProfileIndex (Finset.univ\U).card) : ℤ :=
  2*(U.card : ℤ)+1-2*(((∑ i∈U, h i) : ℕ) : ℤ)-(carrierSlots S.emptyCuspData U : ℤ)+(p.one : ℤ)-(p.stable : ℤ)

/-- Literal source leading equality conditions on the ORIGINAL incidence
and complete outside profile; no leading-pattern result is stored as data. -/
def Leading (S : CutSkeleton r q) (U : Finset (Fin q)) (h : Fin q → ℕ)
    (p : ProfileIndex (Finset.univ\U).card) : Prop :=
  (∑ i∈U, h i)=0 ∧ p.two=0 ∧ p.stable=1 ∧ (S.emptyCuspData.internalEdges U).card=0 ∧
    carrierSlots S.emptyCuspData U=p.one+U.card

/-- Connectedness gives the exact leading-power upper bound. -/
theorem sourceExponent_le (S : CutSkeleton r q) (hS : S.Connected)
    (U : Finset (Fin q)) (h : Fin q → ℕ) (p : ProfileIndex (Finset.univ\U).card)
    (hCover : ∀ f : Fin r, S.edgeVertex (f,0)∈U ∨ S.edgeVertex (f,1)∈U)
    (hw : 1≤p.stable) : sourceExponent S U h p≤(U.card : ℤ) := by
  have hc := WP.V5.Stage1.ProfilePower.source_connected S U p.order hS hCover
  have hk := carrierSlots_eq_edges_add_internal S.emptyCuspData U hCover
  unfold sourceExponent
  omega

/-- All source equality conditions follow from the true original connected
guard. No topology, genus-loss or classification result is a new premise. -/
theorem sourceExponent_eq_iff (S : CutSkeleton r q) (hS : S.Connected)
    (U : Finset (Fin q)) (h : Fin q → ℕ) (p : ProfileIndex (Finset.univ\U).card)
    (hCover : ∀ f : Fin r, S.edgeVertex (f,0)∈U ∨ S.edgeVertex (f,1)∈U)
    (hw : 1≤p.stable) : sourceExponent S U h p=(U.card : ℤ) ↔ Leading S U h p := by
  have hc := WP.V5.Stage1.ProfilePower.source_connected S U p.order hS hCover
  have hk := carrierSlots_eq_edges_add_internal S.emptyCuspData U hCover
  unfold sourceExponent Leading
  omega

theorem nonleading_sourceExponent_le (S : CutSkeleton r q) (hS : S.Connected)
    (U : Finset (Fin q)) (h : Fin q → ℕ) (p : ProfileIndex (Finset.univ\U).card)
    (hCover : ∀ f : Fin r, S.edgeVertex (f,0)∈U ∨ S.edgeVertex (f,1)∈U)
    (hw : 1≤p.stable) (hn : ¬Leading S U h p) : sourceExponent S U h p≤(U.card : ℤ)-1 := by
  have hb := sourceExponent_le S hS U h p hCover hw
  have he : sourceExponent S U h p≠(U.card : ℤ) := fun he => hn ((sourceExponent_eq_iff S hS U h p hCover hw).mp he)
  omega

def stableProfiles (S : CutSkeleton r q) (U : Finset (Fin q)) : Finset (ProfileIndex (Finset.univ\U).card) :=
  (validProfiles S U).filter (fun p => 1≤p.stable)

end WP.V5.Stage1.ProfileAggregate
