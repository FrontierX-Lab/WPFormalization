import Papers.WP.Proof.Topology.RationalSingularMayerVietoris
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Papers.WP.Proof.Topology.RationalFiniteNativeGraphHomology

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Set
open WP.Topology.RationalSingularChains WP.Topology.RationalSubdivision

namespace WP.Topology.RationalMayerVietoris

variable {X Y : TopCat.{0}} (f : X ⟶ Y)

/-- Restrict the actual continuous map, using only its set-theoretic maps-to property. -/
def pieceMap (U : Set X) (U' : Set Y) (h : MapsTo f U U') : TopCat.of U ⟶ TopCat.of U' :=
  TopCat.ofHom ⟨fun x => ⟨f x.val, h x.property⟩, (f.hom.continuous.comp
    continuous_subtype_val).subtype_mk _⟩

def pieceChainMap (U : Set X) (U' : Set Y) (h : MapsTo f U U') :
    chains (singularSubset X U) ⟶ chains (singularSubset Y U') :=
  (subsetImageChainIso X U).inv ≫ singularMap (pieceMap f U U' h) ≫
    (subsetImageChainIso Y U').hom

@[reassoc] lemma pieceChainMap_inclusion (U : Set X) (U' : Set Y) (h : MapsTo f U U') :
    pieceChainMap f U U' h ≫ inclusion (singularSubset Y U') =
      inclusion (singularSubset X U) ≫ singularMap f := by
  dsimp only [pieceChainMap]
  rw [Category.assoc, Category.assoc, subsetImageChainIso_inclusion,
]
  change (subsetImageChainIso X U).inv ≫ singularMap (pieceMap f U U' h) ≫
    singularMap (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩) = _
  rw [singularMap_comp]
  have he : pieceMap f U U' h ≫ TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ =
      TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ ≫ f := rfl
  rw [he, ← singularMap_comp, ← Category.assoc]
  congr 1
  change (subsetImageChainIso X U).inv ≫
    RelativeSingular.inclusionChain (TopPair.ofSubset U) = _
  rw [← subsetImageChainIso_inclusion X U, Iso.inv_hom_id_assoc]

variable (U V : Set X) (U' V' : Set Y) (hU : MapsTo f U U') (hV : MapsTo f V V')

include hU hV in
lemma intersection_mapsTo : MapsTo f (U ∩ V) (U' ∩ V') :=
  fun _ h => ⟨hU h.1, hV h.2⟩

/-- The map on the original intersection chain objects, not an arbitrary chain map. -/
def intersectionMap : chains (singularSubset X U ⊓ singularSubset X V :
    (TopCat.toSSet.obj X).Subcomplex) ⟶
    chains (singularSubset Y U' ⊓ singularSubset Y V' :
      (TopCat.toSSet.obj Y).Subcomplex) :=
  (intersectionChainIso X U V).inv ≫
    singularMap (pieceMap f (U ∩ V) (U' ∩ V') (intersection_mapsTo f U V U' V' hU hV)) ≫
      (intersectionChainIso Y U' V').hom

@[reassoc] lemma intersectionMap_inclusion :
    intersectionMap f U V U' V' hU hV ≫ inclusion
      (singularSubset Y U' ⊓ singularSubset Y V' : (TopCat.toSSet.obj Y).Subcomplex) =
    inclusion (singularSubset X U ⊓ singularSubset X V :
      (TopCat.toSSet.obj X).Subcomplex) ≫ singularMap f := by
  dsimp only [intersectionMap]
  rw [Category.assoc, Category.assoc, intersectionChainIso_inclusion,
]
  change (intersectionChainIso X U V).inv ≫ singularMap
    (pieceMap f (U ∩ V) (U' ∩ V') (intersection_mapsTo f U V U' V' hU hV)) ≫
    singularMap (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩) = _
  rw [singularMap_comp]
  have he : pieceMap f (U ∩ V) (U' ∩ V') (intersection_mapsTo f U V U' V' hU hV) ≫
      TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ =
      TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ ≫ f := rfl
  rw [he, ← singularMap_comp, ← Category.assoc]
  congr 1
  change (intersectionChainIso X U V).inv ≫
    RelativeSingular.inclusionChain (TopPair.ofSubset (U ∩ V)) = _
  rw [← intersectionChainIso_inclusion X U V, Iso.inv_hom_id_assoc]

lemma intersectionMap_left :
    intersectionMap f U V U' V' hU hV ≫ subMap inf_le_left =
      subMap inf_le_left ≫ pieceChainMap f U U' hU := by
  apply (cancel_mono (inclusion (singularSubset Y U'))).mp
  simp only [Category.assoc, subMap_inclusion, intersectionMap_inclusion,
    pieceChainMap_inclusion]
  rw [← Category.assoc, subMap_inclusion]

lemma intersectionMap_right :
    intersectionMap f U V U' V' hU hV ≫ subMap inf_le_right =
      subMap inf_le_right ≫ pieceChainMap f V V' hV := by
  apply (cancel_mono (inclusion (singularSubset Y V'))).mp
  simp only [Category.assoc, subMap_inclusion, intersectionMap_inclusion,
    pieceChainMap_inclusion]
  rw [← Category.assoc, subMap_inclusion]

def unionMap : chains (singularSubset X U ⊔ singularSubset X V :
    (TopCat.toSSet.obj X).Subcomplex) ⟶
    chains (singularSubset Y U' ⊔ singularSubset Y V' :
      (TopCat.toSSet.obj Y).Subcomplex) :=
  SSet.chainComplexMap (SSet.Subcomplex.lift
    ((singularSubset X U ⊔ singularSubset X V : (TopCat.toSSet.obj X).Subcomplex).ι ≫
      TopCat.toSSet.map f) (by
        rintro Δ σ ⟨τ, rfl⟩
        rcases τ.property with h | h
        · left
          apply (RelativeSingular.mem_subset_singularImage_iff Y U' Δ _).mpr
          rintro y ⟨t, rfl⟩
          exact hU ((RelativeSingular.mem_subset_singularImage_iff X U Δ _).mp h
            ⟨t, rfl⟩)
        · right
          apply (RelativeSingular.mem_subset_singularImage_iff Y V' Δ _).mpr
          rintro y ⟨t, rfl⟩
          exact hV ((RelativeSingular.mem_subset_singularImage_iff X V Δ _).mp h
            ⟨t, rfl⟩))) coefficient

@[reassoc] lemma unionMap_inclusion :
    unionMap f U V U' V' hU hV ≫ inclusion
      (singularSubset Y U' ⊔ singularSubset Y V' : (TopCat.toSSet.obj Y).Subcomplex) =
    inclusion (singularSubset X U ⊔ singularSubset X V :
      (TopCat.toSSet.obj X).Subcomplex) ≫ singularMap f := by
  dsimp only [unionMap, RationalSingularChains.inclusion, singularMap]
  rw [← Functor.map_comp, ← Functor.map_comp]
  rfl

/-- A genuinely induced morphism of the original small-cover short exact sequences. -/
def coverSequenceMap : rawSequence X U V ⟶ rawSequence Y U' V' where
  τ₁ := intersectionMap f U V U' V' hU hV
  τ₂ := biprod.map (pieceChainMap f U U' hU) (pieceChainMap f V V' hV)
  τ₃ := unionMap f U V U' V' hU hV
  comm₁₂ := by
    change intersectionMap f U V U' V' hU hV ≫ signedDiag _ _ =
      signedDiag _ _ ≫ biprod.map (pieceChainMap f U U' hU) (pieceChainMap f V V' hV)
    apply biprod.hom_ext
    · simp only [Category.assoc, biprod.map_fst, signedDiag_fst]
      rw [← Category.assoc, signedDiag_fst]
      exact intersectionMap_left f U V U' V' hU hV
    · simp only [Category.assoc, biprod.map_snd, signedDiag_snd, Preadditive.comp_neg]
      rw [← Category.assoc, signedDiag_snd, Preadditive.neg_comp]
      exact congrArg Neg.neg (intersectionMap_right f U V U' V' hU hV)
  comm₂₃ := by
    change biprod.map (pieceChainMap f U U' hU) (pieceChainMap f V V' hV) ≫ coverSum _ _ =
      coverSum _ _ ≫ unionMap f U V U' V' hU hV
    apply (cancel_mono (inclusion (singularSubset Y U' ⊔ singularSubset Y V' :
      (TopCat.toSSet.obj Y).Subcomplex))).mp
    simp only [Category.assoc, unionMap_inclusion]
    apply biprod.hom_ext'
    · simp only [biprod.inl_map_assoc, inl_coverSum_assoc, subMap_inclusion,
        pieceChainMap_inclusion, subMap_inclusion_assoc]
    · simp only [biprod.inr_map_assoc, inr_coverSum_assoc, subMap_inclusion,
        pieceChainMap_inclusion, subMap_inclusion_assoc]


include hU hV in
/-- Naturality is applied to this explicit short-exact diagram. -/
theorem rawConnecting_naturality (n : ℕ) :
    (rawShortExact X U V).δ (n + 1) n rfl ≫
        HomologicalComplex.homologyMap (intersectionMap f U V U' V' hU hV) n =
      HomologicalComplex.homologyMap (unionMap f U V U' V' hU hV) (n + 1) ≫
        (rawShortExact Y U' V').δ (n + 1) n rfl :=
  HomologicalComplex.HomologySequence.δ_naturality
    (coverSequenceMap f U V U' V' hU hV) (rawShortExact X U V)
      (rawShortExact Y U' V') (n + 1) n rfl

include hU hV in
lemma leftHomology_naturality (n : ℕ) :
    HomologicalComplex.homologyMap (intersectionMap f U V U' V' hU hV) n ≫
      (leftHomologyIso Y U' V' n).hom =
    (leftHomologyIso X U V n).hom ≫ RationalHomology.map
      (pieceMap f (U ∩ V) (U' ∩ V') (intersection_mapsTo f U V U' V' hU hV)).hom n := by
  change HomologicalComplex.homologyMap _ n ≫
    HomologicalComplex.homologyMap (intersectionChainIso Y U' V').inv n =
      HomologicalComplex.homologyMap (intersectionChainIso X U V).inv n ≫
        HomologicalComplex.homologyMap (singularMap
          (pieceMap f (U ∩ V) (U' ∩ V') (intersection_mapsTo f U V U' V' hU hV))) n
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
  congr 1
  simp only [intersectionMap, Category.assoc, Iso.hom_inv_id, Category.comp_id]

include hU hV in
lemma rightHomology_naturality
    (hx : ∀ x : X, x ∈ interior U ∨ x ∈ interior V)
    (hy : ∀ y : Y, y ∈ interior U' ∨ y ∈ interior V') (n : ℕ) :
    HomologicalComplex.homologyMap (unionMap f U V U' V' hU hV) n ≫
      (rightHomologyIso Y U' V' hy n).hom =
      (rightHomologyIso X U V hx n).hom ≫ RationalHomology.map f.hom n := by
  change HomologicalComplex.homologyMap _ n ≫
    HomologicalComplex.homologyMap (inclusion _) n =
      HomologicalComplex.homologyMap (inclusion _) n ≫
        HomologicalComplex.homologyMap (singularMap f) n
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
    unionMap_inclusion]

include hU hV in
lemma rightHomology_inverse_naturality
    (hx : ∀ x : X, x ∈ interior U ∨ x ∈ interior V)
    (hy : ∀ y : Y, y ∈ interior U' ∨ y ∈ interior V') (n : ℕ) :
    (rightHomologyIso X U V hx n).inv ≫
      HomologicalComplex.homologyMap (unionMap f U V U' V' hU hV) n =
      RationalHomology.map f.hom n ≫ (rightHomologyIso Y U' V' hy n).inv := by
  apply (cancel_mono (rightHomologyIso Y U' V' hy n).hom).mp
  rw [Category.assoc, rightHomology_naturality f U V U' V' hU hV hx hy n,
    Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

include hU hV in
/-- The actual singular MV connecting maps commute under the specified continuous cover map. -/
theorem connecting_naturality
    (hx : ∀ x : X, x ∈ interior U ∨ x ∈ interior V)
    (hy : ∀ y : Y, y ∈ interior U' ∨ y ∈ interior V') (n : ℕ) :
    connecting X U V hx n ≫ RationalHomology.map
      (pieceMap f (U ∩ V) (U' ∩ V') (intersection_mapsTo f U V U' V' hU hV)).hom n =
      RationalHomology.map f.hom (n + 1) ≫ connecting Y U' V' hy n := by
  unfold connecting
  simp only [Category.assoc]
  rw [← leftHomology_naturality f U V U' V' hU hV n]
  rw [← Category.assoc ((rawShortExact X U V).δ (n + 1) n rfl),
    rawConnecting_naturality f U V U' V' hU hV n]
  simp only [← Category.assoc]
  rw [rightHomology_inverse_naturality f U V U' V' hU hV hx hy (n + 1)]

end WP.Topology.RationalMayerVietoris

namespace WP.Topology.RationalNativeGraph

variable {X Y V J V' J' : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable (d : Data X V J) (d' : Data Y V' J')
variable [Finite V] [Finite J] [Finite V'] [Finite J'] [T2Space X] [T2Space Y]

/-- The native graph delta square, under genuine continuous maps of its two actual opens. -/
theorem graphDelta_naturality (g : C(Space d, Space d'))
    (hstar : MapsTo g (stars d) (stars d')) (hedge : MapsTo g (edges d) (edges d')) :
    graphDelta d ≫ RationalHomology.map
      (RationalMayerVietoris.pieceMap (TopCat.ofHom g) (stars d ∩ edges d)
        (stars d' ∩ edges d') (fun _ h => ⟨hstar h.1, hedge h.2⟩)).hom 0 =
      RationalHomology.map g 1 ≫ graphDelta d' :=
  RationalMayerVietoris.connecting_naturality (TopCat.ofHom g)
    (stars d) (edges d) (stars d') (edges d') hstar hedge (cover d) (cover d') 0

end WP.Topology.RationalNativeGraph
