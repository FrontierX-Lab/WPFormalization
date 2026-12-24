import Papers.WP.Proof.Local.CuspLabels.Labels
import Papers.WP.Proof.Local.CosetUnfolding.SubgroupSurface
import Papers.WP.Proof.Local.RootClosed.Vertex

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set
namespace WP.V5.Local.CuspLabels
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CosetUnfolding WP.V5.Local.FN

variable (Gamma : SurfaceGroup) (H : Subgroup (Deck Gamma))

def ambientDeck : Deck (subgroupSurface Gamma H) →* Deck Gamma where
  toFun b := ⟨b.val,subgroupPSL_le Gamma H b.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem ambientDeck_val (b : Deck (subgroupSurface Gamma H)) : (ambientDeck Gamma H b : PSL2) = (b : PSL2) := rfl

lemma ambientDeck_mem (b : Deck (subgroupSurface Gamma H)) : ambientDeck Gamma H b ∈ H := by
  obtain ⟨d,hd,he⟩ := Subgroup.mem_map.mp b.property
  have he' : d = ambientDeck Gamma H b := Subtype.ext he
  exact he' ▸ hd

def intoSubgroup (b : Deck Gamma) (hb : b ∈ H) : Deck (subgroupSurface Gamma H) :=
  ⟨b.val,Subgroup.mem_map.mpr ⟨b,hb,rfl⟩⟩

@[simp] theorem ambientDeck_intoSubgroup (b : Deck Gamma) (hb : b ∈ H) :
    ambientDeck Gamma H (intoSubgroup Gamma H b hb) = b := rfl

lemma primitive_intoSubgroup (b : Deck Gamma) (hb : b ∈ H) (hp : IsPrimitiveDeck Gamma b) :
    IsPrimitiveDeck (subgroupSurface Gamma H) (intoSubgroup Gamma H b hb) := by
  constructor
  · intro he
    exact hp.1 (congrArg (ambientDeck Gamma H) he)
  · intro d k hk he
    apply hp.2 (ambientDeck Gamma H d) k hk
    simpa only [map_pow,ambientDeck_intoSubgroup] using congrArg (ambientDeck Gamma H) he

universe u
variable {G : Type u} [Group G]

lemma mem_of_zpow_mem (K : Subgroup G)
    (hRoot : ∀ b : G, ∀ m : ℕ, 0 < m → b^m ∈ K → b ∈ K)
    (b : G) (m : ℤ) (hm : m ≠ 0) (hp : b^m ∈ K) : b ∈ K := by
  cases m with
  | ofNat k =>
    have hk : k ≠ 0 := by
      intro he
      apply hm
      rw [he]
      rfl
    apply hRoot b k (Nat.pos_of_ne_zero hk)
    change b ^ (k : ℤ) ∈ K at hp
    simpa only [zpow_natCast] using hp
  | negSucc k =>
    apply hRoot b (k+1) (by omega)
    simpa only [zpow_negSucc,inv_inv] using K.inv_mem hp

end WP.V5.Local.CuspLabels
