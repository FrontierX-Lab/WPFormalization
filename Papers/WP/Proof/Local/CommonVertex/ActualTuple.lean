import Papers.WP.Proof.Local.CommonVertex.ActualUniqueness
import Papers.WP.Proof.Local.TupleAnnular.ShortWordBounds

/-! The cut action's actual deck-subgroup closure is exactly the original
based tuple's PSL subgroup. No arbitrary carrier/group label is selected. -/
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane Classical
namespace WP.V5.Local.CommonVertex
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CutTree
open WP.V5.Local.TupleAnnular
variable (Gamma : SurfaceGroup) {j : ℕ} (a : Fin j → PSL2)
    (hΓ : ∀ i, a i ∈ Gamma.val.group)

def deckTuple (i : Fin j) : Deck Gamma := ⟨a i, hΓ i⟩
def deckBasedLetters : Finset (Deck Gamma) :=
  Finset.univ.image (deckTuple Gamma a hΓ) ∪
    Finset.univ.image (fun i => (deckTuple Gamma a hΓ i)⁻¹)
def deckGeneratedGroup : Subgroup (Deck Gamma) :=
  Subgroup.closure (deckBasedLetters Gamma a hΓ : Set (Deck Gamma))

theorem deckBasedLetters_image :
    (deckBasedLetters Gamma a hΓ).image (fun g : Deck Gamma => (g : PSL2)) = basedLetters a := by
  simp [deckBasedLetters, basedLetters, Finset.image_union, Finset.image_image, deckTuple,
    Function.comp_def]

theorem deckGeneratedGroup_image :
    (deckGeneratedGroup Gamma a hΓ).map Gamma.val.group.subtype = tupleGeneratedGroup a := by
  rw [deckGeneratedGroup, MonoidHom.map_closure]
  have he : Gamma.val.group.subtype '' (deckBasedLetters Gamma a hΓ : Set (Deck Gamma)) =
      (basedLetters a : Set PSL2) := by
    rw [← Finset.coe_image]
    exact congrArg (fun s : Finset PSL2 => (s : Set PSL2)) (deckBasedLetters_image Gamma a hΓ)
  rw [he]
  rfl

variable {m : ℕ} (cut : Fin m → PSLAxis Gamma)

theorem generated_le_stabilizer_iff (c : Vertex Gamma cut) :
    deckGeneratedGroup Gamma a hΓ ≤ componentStabilizer Gamma cut c ↔
      tupleGeneratedGroup a ≤ (componentStabilizer Gamma cut c).map Gamma.val.group.subtype := by
  rw [← deckGeneratedGroup_image Gamma a hΓ]
  constructor
  · intro hh x hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨y, hh hy, rfl⟩
  · intro hh x hx
    obtain ⟨y, hy, he⟩ := hh ⟨x, hx, rfl⟩
    have hxy : y = x := Subtype.ext he
    exact hxy ▸ hy

/-- A conditional actual-PSL common vertex statement, preserving the literal
original H=closure{a_i,a_i⁻¹}. Ellipticity is still an unproved geometric input
here; the conclusion is not a completed short-word carrier theorem. -/
theorem actual_tuple_unique_vertex (hs : IsSimpleCut Gamma cut)
    (hB : ∀ b ∈ deckBasedLetters Gamma a hΓ, ∃ c : Vertex Gamma cut,
      componentAction Gamma cut b c = c)
    (hBB : ∀ b ∈ deckBasedLetters Gamma a hΓ, ∀ d ∈ deckBasedLetters Gamma a hΓ,
      ∃ c : Vertex Gamma cut, componentAction Gamma cut (b * d) c = c)
    (hn : ∃ i k : Fin j, ¬Commute (a i) (a k)) :
    ∃! c : Vertex Gamma cut,
      tupleGeneratedGroup a ≤ (componentStabilizer Gamma cut c).map Gamma.val.group.subtype := by
  obtain ⟨i, k, hik⟩ := hn
  have hnc : ¬Commute (deckTuple Gamma a hΓ i) (deckTuple Gamma a hΓ k) := by
    intro hh
    apply hik
    exact congrArg (fun x : Deck Gamma => (x : PSL2)) hh.eq
  have hmem (q : Fin j) : deckTuple Gamma a hΓ q ∈ deckBasedLetters Gamma a hΓ :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩)
  obtain ⟨c, hc, huniq⟩ := unique_generated_group_component Gamma cut hs
    (deckBasedLetters Gamma a hΓ) hB hBB ⟨_, hmem i, _, hmem k, hnc⟩
  refine ⟨c, (generated_le_stabilizer_iff Gamma a hΓ cut c).1 hc, ?_⟩
  intro d hd
  exact huniq d ((generated_le_stabilizer_iff Gamma a hΓ cut d).2 hd)

end WP.V5.Local.CommonVertex
