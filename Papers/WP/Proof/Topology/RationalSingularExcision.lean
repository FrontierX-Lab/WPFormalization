import Papers.WP.Proof.Topology.RationalSmallChainQuasiIso

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open WP.Topology.RationalSingularChains
open scoped Simplicial

namespace WP.Topology.RationalSubdivision

def twoPieces {X : TopCat.{0}} (U V : Set X) (b : Bool) : Set X := Bool.rec U V b

lemma smallSing_twoPieces (X : TopCat.{0}) (U V : Set X) :
    smallSing X (twoPieces U V) = singularSubset X U ⊔ singularSubset X V := by
  simp only [smallSing, iSup_bool_eq, twoPieces]
  exact sup_comm _ _

lemma unionInclusion_quasiIso (X : TopCat.{0}) (U V : Set X)
    (hcover : ∀ x : X, x ∈ interior U ∨ x ∈ interior V) :
    QuasiIso (inclusion (singularSubset X U ⊔ singularSubset X V)) := by
  have hc (x : X) : ∃ b : Bool, x ∈ interior (twoPieces U V b) := by
    rcases hcover x with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  have h := smallInclusion_quasiIso X (twoPieces U V) hc
  change QuasiIso (inclusion (smallSing X (twoPieces U V))) at h
  rw [smallSing_twoPieces X U V] at h
  exact h

/-- The old quotient comparison, placed in its actual short exact sequence diagram. -/
def excisionSequenceMap (X : TopCat.{0}) (U V : Set X) :
    (unionPair (singularSubset X U) (singularSubset X V)).chainComplexShortComplex
        coefficient ⟶ RelativeSingular.chainShortComplex (TopPair.ofSubset U) where
  τ₁ := (subsetImageChainIso X U).inv
  τ₂ := inclusion (singularSubset X U ⊔ singularSubset X V)
  τ₃ := smallToOriginal X U V
  comm₁₂ := by
    change (subsetImageChainIso X U).inv ≫
        RelativeSingular.inclusionChain (TopPair.ofSubset U) =
      subMap (show singularSubset X U ≤ singularSubset X U ⊔ singularSubset X V
        from le_sup_left) ≫ inclusion (singularSubset X U ⊔ singularSubset X V)
    rw [subMap_inclusion, ← subsetImageChainIso_inclusion, ← Category.assoc,
      Iso.inv_hom_id, Category.id_comp]
  comm₂₃ := (smallToOriginal_π X U V).symm

lemma smallToOriginal_quasiIso (X : TopCat.{0}) (U V : Set X)
    (hcover : ∀ x : X, x ∈ interior U ∨ x ∈ interior V) :
    QuasiIso (smallToOriginal X U V) := by
  have hi : QuasiIso (subsetImageChainIso X U).inv := inferInstance
  have hu := unionInclusion_quasiIso X U V hcover
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃ (excisionSequenceMap X U V)
    ((unionPair (singularSubset X U) (singularSubset X V)).shortExact_chainComplexShortComplex
      coefficient) (RelativeSingular.chain_shortExact (TopPair.ofSubset U)) hi hu

/-- The original TopPair-induced map itself is a quasi-isomorphism, not just a specification. -/
theorem restrictedPairMap_quasiIso (X : TopCat.{0}) (U V : Set X)
    (hcover : ∀ x : X, x ∈ interior U ∨ x ∈ interior V) :
    QuasiIso (RelativeSingular.chainMap (restrictedPairMap X U V)) := by
  have : QuasiIso (smallToOriginal X U V) := smallToOriginal_quasiIso X U V hcover
  rw [← smallRelative_factorization]
  infer_instance

/-- Actual original relative singular homology; no chain-object IsIso is asserted. -/
theorem restrictedPairMap_homology_isIso (X : TopCat.{0}) (U V : Set X)
    (hcover : ∀ x : X, x ∈ interior U ∨ x ∈ interior V) (n : ℕ) :
    IsIso (RelativeSingular.map (restrictedPairMap X U V) n) := by
  have := restrictedPairMap_quasiIso X U V hcover
  exact (_root_.quasiIsoAt_iff_isIso_homologyMap _ n).mp inferInstance

noncomputable def restrictedPairHomologyIso (X : TopCat.{0}) (U V : Set X)
    (hcover : ∀ x : X, x ∈ interior U ∨ x ∈ interior V) (n : ℕ) :
    RelativeSingular.group (restrictedPair X U V) n ≅
      RelativeSingular.group (TopPair.ofSubset U) n := by
  have := restrictedPairMap_homology_isIso X U V hcover n
  exact asIso (RelativeSingular.map (restrictedPairMap X U V) n)

/-- Ordinary singular excision for arbitrary Z with closure Z contained in interior U. -/
theorem excision_quasiIso (X : TopCat.{0}) (U Z : Set X)
    (hZ : closure Z ⊆ interior U) :
    QuasiIso (RelativeSingular.chainMap (restrictedPairMap X U Zᶜ)) := by
  apply restrictedPairMap_quasiIso
  intro x
  by_cases hx : x ∈ closure Z
  · exact Or.inl (hZ hx)
  · exact Or.inr (by simpa only [interior_compl, Set.mem_compl_iff] using hx)

theorem excision_homology_isIso (X : TopCat.{0}) (U Z : Set X)
    (hZ : closure Z ⊆ interior U) (n : ℕ) :
    IsIso (RelativeSingular.map (restrictedPairMap X U Zᶜ) n) := by
  have := excision_quasiIso X U Z hZ
  exact (_root_.quasiIsoAt_iff_isIso_homologyMap _ n).mp inferInstance

end WP.Topology.RationalSubdivision
