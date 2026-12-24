import Papers.WP.Proof.Topology.RationalSingularExcision
import Papers.WP.Proof.Topology.RationalIntervalBoundaryHomology
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open WP.Topology.RationalSingularChains WP.Topology.RationalSubdivision
open scoped Simplicial
attribute [local instance] preservesBinaryBiproduct_of_preservesBiproduct

namespace WP.Topology.RationalMayerVietoris

abbrev homology := RationalHomology.group
abbrev rawSequence (X : TopCat.{0}) (U V : Set X) :=
  coverSequence (singularSubset X U) (singularSubset X V)

abbrev rawShortExact (X : TopCat.{0}) (U V : Set X) :=
  cover_shortExact (singularSubset X U) (singularSubset X V)

def intersectionChainIso (X : TopCat.{0}) (U V : Set X) :
    RelativeSingular.absoluteChain (TopCat.of ↥(U ∩ V)) ≅
      chains (singularSubset X U ⊓ singularSubset X V : (TopCat.toSSet.obj X).Subcomplex) :=
  subsetImageChainIso X (U ∩ V) ≪≫
    ((SSet.chainComplexFunctor (ModuleCat ℚ)).obj coefficient).mapIso
      (SSet.Subcomplex.eqToIso (singularSubset_inter X U V))

def leftHomologyIso (X : TopCat.{0}) (U V : Set X) (n : ℕ) :
    ((rawSequence X U V).X₁).homology n ≅ homology ↥(U ∩ V) n :=
  ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.down ℕ) n).mapIso
    (intersectionChainIso X U V)).symm

def subsetHomologyIso (X : TopCat.{0}) (U : Set X) (n : ℕ) :
    (chains (singularSubset X U)).homology n ≅ homology U n :=
  ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.down ℕ) n).mapIso
    (subsetImageChainIso X U)).symm

def middleHomologyIso (X : TopCat.{0}) (U V : Set X) (n : ℕ) :
    ((rawSequence X U V).X₂).homology n ≅ homology U n ⊞ homology V n :=
  (HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.down ℕ) n).mapBiprod
      (chains (singularSubset X U)) (chains (singularSubset X V)) ≪≫
    biprod.mapIso (subsetHomologyIso X U n) (subsetHomologyIso X V n)

def rightHomologyIso (X : TopCat.{0}) (U V : Set X)
    (hcover : ∀ x : X, x ∈ interior U ∨ x ∈ interior V) (n : ℕ) :
    ((rawSequence X U V).X₃).homology n ≅ homology X n := by
  have := unionInclusion_quasiIso X U V hcover
  exact asIso (HomologicalComplex.homologyMap
    (inclusion (singularSubset X U ⊔ singularSubset X V)) n)

def leftMap (X : TopCat.{0}) (U V : Set X) (n : ℕ) :
    homology ↥(U ∩ V) n ⟶ homology U n ⊞ homology V n :=
  (leftHomologyIso X U V n).inv ≫
    HomologicalComplex.homologyMap (rawSequence X U V).f n ≫
      (middleHomologyIso X U V n).hom

def sumMap (X : TopCat.{0}) (U V : Set X)
    (hcover : ∀ x : X, x ∈ interior U ∨ x ∈ interior V) (n : ℕ) :
    homology U n ⊞ homology V n ⟶ homology X n :=
  (middleHomologyIso X U V n).inv ≫
    HomologicalComplex.homologyMap (rawSequence X U V).g n ≫
      (rightHomologyIso X U V hcover n).hom

def connecting (X : TopCat.{0}) (U V : Set X)
    (hcover : ∀ x : X, x ∈ interior U ∨ x ∈ interior V) (n : ℕ) :
    homology X (n + 1) ⟶ homology ↥(U ∩ V) n :=
  (rightHomologyIso X U V hcover (n + 1)).inv ≫
    (rawShortExact X U V).δ (n + 1) n rfl ≫ (leftHomologyIso X U V n).hom

private def transportedSequence {C : Type*} [Category C] [Preadditive C]
    (S : ShortComplex C) {A B D : C} (e₁ : S.X₁ ≅ A) (e₂ : S.X₂ ≅ B)
    (e₃ : S.X₃ ≅ D) : ShortComplex C :=
  ShortComplex.mk (e₁.inv ≫ S.f ≫ e₂.hom) (e₂.inv ≫ S.g ≫ e₃.hom) (by
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc S.f S.g,
      S.zero, zero_comp, comp_zero])

private lemma transportedSequence_exact {C : Type*} [Category C] [Preadditive C]
    (S : ShortComplex C) {A B D : C} (e₁ : S.X₁ ≅ A) (e₂ : S.X₂ ≅ B)
    (e₃ : S.X₃ ≅ D) (hS : S.Exact) :
    (transportedSequence S e₁ e₂ e₃).Exact := by
  let e : S ≅ transportedSequence S e₁ e₂ e₃ := ShortComplex.isoMk e₁ e₂ e₃
    (by simp [transportedSequence]) (by simp [transportedSequence])
  exact ShortComplex.exact_of_iso e hS

lemma exact_middle (X : TopCat.{0}) (U V : Set X)
    (hcover : ∀ x : X, x ∈ interior U ∨ x ∈ interior V) (n : ℕ) :
    (transportedSequence
      ((rawSequence X U V).map
        (HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.down ℕ) n))
      (leftHomologyIso X U V n) (middleHomologyIso X U V n)
      (rightHomologyIso X U V hcover n)).Exact :=
  transportedSequence_exact _ _ _ _ ((rawShortExact X U V).homology_exact₂ n)

lemma exact_left (X : TopCat.{0}) (U V : Set X)
    (hcover : ∀ x : X, x ∈ interior U ∨ x ∈ interior V) (n : ℕ) :
    (transportedSequence
      (ShortComplex.mk _ _ ((rawShortExact X U V).δ_comp (n + 1) n rfl))
      (rightHomologyIso X U V hcover (n + 1)) (leftHomologyIso X U V n)
      (middleHomologyIso X U V n)).Exact :=
  transportedSequence_exact _ _ _ _ ((rawShortExact X U V).homology_exact₁ (n + 1) n rfl)

lemma exact_right (X : TopCat.{0}) (U V : Set X)
    (hcover : ∀ x : X, x ∈ interior U ∨ x ∈ interior V) (n : ℕ) :
    (transportedSequence
      (ShortComplex.mk _ _ ((rawShortExact X U V).comp_δ (n + 1) n rfl))
      (middleHomologyIso X U V (n + 1)) (rightHomologyIso X U V hcover (n + 1))
      (leftHomologyIso X U V n)).Exact :=
  transportedSequence_exact _ _ _ _ ((rawShortExact X U V).homology_exact₃ (n + 1) n rfl)


def subsetInclusion {X : TopCat.{0}} {U V : Set X} (h : U ⊆ V) :
    TopCat.of U ⟶ TopCat.of V :=
  TopCat.ofHom ⟨fun x => ⟨x.val, h x.property⟩, by fun_prop⟩

lemma subsetChainIso_natural {X : TopCat.{0}} {U V : Set X} (h : U ⊆ V) :
    (subsetImageChainIso X U).hom ≫ subMap (singularSubset_mono X h) =
      singularMap (subsetInclusion h) ≫ (subsetImageChainIso X V).hom := by
  apply (cancel_mono (inclusion (singularSubset X V))).mp
  simp only [Category.assoc, subMap_inclusion, subsetImageChainIso_inclusion]
  change singularMap (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩) =
    singularMap (subsetInclusion h) ≫
      singularMap (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)
  rw [singularMap_comp]
  rfl

private lemma eqChainIso_inclusion {S : SSet.{0}} {A B : S.Subcomplex} (h : A = B) :
    (((SSet.chainComplexFunctor (ModuleCat ℚ)).obj coefficient).mapIso
      (SSet.Subcomplex.eqToIso h)).hom ≫ inclusion B = inclusion A := by
  subst B
  simp [SSet.Subcomplex.eqToIso]

lemma intersectionChainIso_inclusion (X : TopCat.{0}) (U V : Set X) :
    (intersectionChainIso X U V).hom ≫
      inclusion (singularSubset X U ⊓ singularSubset X V : (TopCat.toSSet.obj X).Subcomplex) =
        RelativeSingular.inclusionChain (TopPair.ofSubset (U ∩ V)) := by
  rw [intersectionChainIso, Iso.trans_hom, Category.assoc, eqChainIso_inclusion,
    subsetImageChainIso_inclusion]

lemma intersectionChainIso_left (X : TopCat.{0}) (U V : Set X) :
    (intersectionChainIso X U V).hom ≫ subMap
      (show singularSubset X U ⊓ singularSubset X V ≤ singularSubset X U from inf_le_left) =
        singularMap (subsetInclusion (Set.inter_subset_left : U ∩ V ⊆ U)) ≫
          (subsetImageChainIso X U).hom := by
  apply (cancel_mono (inclusion (singularSubset X U))).mp
  simp only [Category.assoc, subMap_inclusion, intersectionChainIso_inclusion,
    subsetImageChainIso_inclusion]
  change singularMap (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩) =
    singularMap (subsetInclusion Set.inter_subset_left) ≫
      singularMap (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)
  rw [singularMap_comp]
  rfl

lemma intersectionChainIso_right (X : TopCat.{0}) (U V : Set X) :
    (intersectionChainIso X U V).hom ≫ subMap
      (show singularSubset X U ⊓ singularSubset X V ≤ singularSubset X V from inf_le_right) =
        singularMap (subsetInclusion (Set.inter_subset_right : U ∩ V ⊆ V)) ≫
          (subsetImageChainIso X V).hom := by
  apply (cancel_mono (inclusion (singularSubset X V))).mp
  simp only [Category.assoc, subMap_inclusion, intersectionChainIso_inclusion,
    subsetImageChainIso_inclusion]
  change singularMap (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩) =
    singularMap (subsetInclusion Set.inter_subset_right) ≫
      singularMap (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)
  rw [singularMap_comp]
  rfl

@[reassoc] lemma middleHomologyIso_fst (X : TopCat.{0}) (U V : Set X) (n : ℕ) :
    (middleHomologyIso X U V n).hom ≫ biprod.fst =
      HomologicalComplex.homologyMap biprod.fst n ≫ (subsetHomologyIso X U n).hom := by
  simp [middleHomologyIso]

@[reassoc] lemma middleHomologyIso_snd (X : TopCat.{0}) (U V : Set X) (n : ℕ) :
    (middleHomologyIso X U V n).hom ≫ biprod.snd =
      HomologicalComplex.homologyMap biprod.snd n ≫ (subsetHomologyIso X V n).hom := by
  simp [middleHomologyIso]

@[reassoc] lemma leftMap_fst (X : TopCat.{0}) (U V : Set X) (n : ℕ) :
    leftMap X U V n ≫ biprod.fst = RationalHomology.map
      (subsetInclusion (Set.inter_subset_left : U ∩ V ⊆ U)).hom n := by
  change HomologicalComplex.homologyMap (intersectionChainIso X U V).hom n ≫
    HomologicalComplex.homologyMap (signedDiag (singularSubset X U) (singularSubset X V)) n ≫
      (middleHomologyIso X U V n).hom ≫ biprod.fst =
    HomologicalComplex.homologyMap
      (singularMap (subsetInclusion (Set.inter_subset_left : U ∩ V ⊆ U))) n
  rw [middleHomologyIso_fst]
  rw [← HomologicalComplex.homologyMap_comp_assoc
    (signedDiag (singularSubset X U) (singularSubset X V)) biprod.fst, signedDiag_fst]
  rw [← HomologicalComplex.homologyMap_comp_assoc, intersectionChainIso_left,
    HomologicalComplex.homologyMap_comp]
  simp only [subsetHomologyIso, Iso.symm_hom, Functor.mapIso_inv]
  let F := HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.down ℕ) n
  change (F.map (singularMap (subsetInclusion Set.inter_subset_left)) ≫
    F.map (subsetImageChainIso X U).hom) ≫ F.map (subsetImageChainIso X U).inv =
      F.map (singularMap (subsetInclusion (Set.inter_subset_left : U ∩ V ⊆ U)))
  rw [Category.assoc, ← F.map_comp, Iso.hom_inv_id, F.map_id, Category.comp_id]


@[reassoc] lemma leftMap_snd (X : TopCat.{0}) (U V : Set X) (n : ℕ) :
    leftMap X U V n ≫ biprod.snd = -RationalHomology.map
      (subsetInclusion (Set.inter_subset_right : U ∩ V ⊆ V)).hom n := by
  change HomologicalComplex.homologyMap (intersectionChainIso X U V).hom n ≫
    HomologicalComplex.homologyMap (signedDiag (singularSubset X U) (singularSubset X V)) n ≫
      (middleHomologyIso X U V n).hom ≫ biprod.snd =
    -HomologicalComplex.homologyMap
      (singularMap (subsetInclusion (Set.inter_subset_right : U ∩ V ⊆ V))) n
  rw [middleHomologyIso_snd]
  rw [← HomologicalComplex.homologyMap_comp_assoc
    (signedDiag (singularSubset X U) (singularSubset X V)) biprod.snd, signedDiag_snd,
    HomologicalComplex.homologyMap_neg, Preadditive.neg_comp, Preadditive.comp_neg]
  change -(HomologicalComplex.homologyMap (intersectionChainIso X U V).hom n ≫
    HomologicalComplex.homologyMap (subMap inf_le_right) n ≫
      (subsetHomologyIso X V n).hom) = _
  rw [← HomologicalComplex.homologyMap_comp_assoc, intersectionChainIso_right,
    HomologicalComplex.homologyMap_comp]
  simp only [subsetHomologyIso, Iso.symm_hom, Functor.mapIso_inv]
  let F := HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.down ℕ) n
  change -((F.map (singularMap (subsetInclusion Set.inter_subset_right)) ≫
    F.map (subsetImageChainIso X V).hom) ≫ F.map (subsetImageChainIso X V).inv) =
      -F.map (singularMap (subsetInclusion (Set.inter_subset_right : U ∩ V ⊆ V)))
  congr 1
  rw [Category.assoc, ← F.map_comp, Iso.hom_inv_id, F.map_id, Category.comp_id]



@[reassoc] lemma inl_middleHomologyIso_inv (X : TopCat.{0}) (U V : Set X) (n : ℕ) :
    biprod.inl ≫ (middleHomologyIso X U V n).inv =
      (subsetHomologyIso X U n).inv ≫ HomologicalComplex.homologyMap biprod.inl n := by
  simp [middleHomologyIso]

@[reassoc] lemma inr_middleHomologyIso_inv (X : TopCat.{0}) (U V : Set X) (n : ℕ) :
    biprod.inr ≫ (middleHomologyIso X U V n).inv =
      (subsetHomologyIso X V n).inv ≫ HomologicalComplex.homologyMap biprod.inr n := by
  simp [middleHomologyIso]

@[reassoc] lemma inl_sumMap (X : TopCat.{0}) (U V : Set X)
    (hcover : ∀ x : X, x ∈ interior U ∨ x ∈ interior V) (n : ℕ) :
    biprod.inl ≫ sumMap X U V hcover n =
      RelativeSingular.inclusionMap (TopPair.ofSubset U) n := by
  simp only [sumMap, ← Category.assoc, inl_middleHomologyIso_inv]
  change HomologicalComplex.homologyMap (subsetImageChainIso X U).hom n ≫
    HomologicalComplex.homologyMap biprod.inl n ≫
      HomologicalComplex.homologyMap (coverSum (singularSubset X U) (singularSubset X V)) n ≫
        HomologicalComplex.homologyMap
          (inclusion (singularSubset X U ⊔ singularSubset X V)) n =
            HomologicalComplex.homologyMap
              (RelativeSingular.inclusionChain (TopPair.ofSubset U)) n
  rw [← HomologicalComplex.homologyMap_comp_assoc biprod.inl, inl_coverSum]
  rw [← HomologicalComplex.homologyMap_comp
    (subMap le_sup_left) (inclusion (singularSubset X U ⊔ singularSubset X V)) n,
    subMap_inclusion]
  rw [← HomologicalComplex.homologyMap_comp, subsetImageChainIso_inclusion]

@[reassoc] lemma inr_sumMap (X : TopCat.{0}) (U V : Set X)
    (hcover : ∀ x : X, x ∈ interior U ∨ x ∈ interior V) (n : ℕ) :
    biprod.inr ≫ sumMap X U V hcover n =
      RelativeSingular.inclusionMap (TopPair.ofSubset V) n := by
  simp only [sumMap, ← Category.assoc, inr_middleHomologyIso_inv]
  change HomologicalComplex.homologyMap (subsetImageChainIso X V).hom n ≫
    HomologicalComplex.homologyMap biprod.inr n ≫
      HomologicalComplex.homologyMap (coverSum (singularSubset X U) (singularSubset X V)) n ≫
        HomologicalComplex.homologyMap
          (inclusion (singularSubset X U ⊔ singularSubset X V)) n =
            HomologicalComplex.homologyMap
              (RelativeSingular.inclusionChain (TopPair.ofSubset V)) n
  rw [← HomologicalComplex.homologyMap_comp_assoc biprod.inr, inr_coverSum]
  rw [← HomologicalComplex.homologyMap_comp
    (subMap le_sup_right) (inclusion (singularSubset X U ⊔ singularSubset X V)) n,
    subMap_inclusion]
  rw [← HomologicalComplex.homologyMap_comp, subsetImageChainIso_inclusion]

lemma sumMap_zero_epi (X : TopCat.{0}) (U V : Set X)
    (hcover : ∀ x : X, x ∈ interior U ∨ x ∈ interior V) :
    Epi (sumMap X U V hcover 0) := by
  have : Epi (((rawSequence X U V).g).f 0) :=
    coverSum_degree_epi (singularSubset X U) (singularSubset X V) 0
  have : Epi (HomologicalComplex.homologyMap (rawSequence X U V).g 0) :=
    HomologicalComplex.epi_homologyMap_of_epi_of_not_rel _ 0 (by intro j; simp)
  dsimp only [sumMap]
  infer_instance

lemma empty_homology_isZero (T : Type) [TopologicalSpace T] [IsEmpty T] (n : ℕ) :
    IsZero (homology T n) := by
  by_cases hn : n = 0
  · subst n
    exact IsZero.of_iso (ModuleCat.isZero_of_subsingleton (ModuleCat.of ℚ (T → ℚ)))
      (RationalHomology.zeroFiniteIso T)
  · exact RationalHomology.isZero_positive_of_totallyDisconnected T n hn

lemma disjoint_sumMap_isIso (X : TopCat.{0}) (U V : Set X)
    (hcover : ∀ x : X, x ∈ interior U ∨ x ∈ interior V)
    (hd : Disjoint U V) (n : ℕ) : IsIso (sumMap X U V hcover n) := by
  let : IsEmpty ↥(U ∩ V) := ⟨fun x => Set.disjoint_left.mp hd x.property.1 x.property.2⟩
  have hz (k : ℕ) := empty_homology_isZero ↥(U ∩ V) k
  have : Mono (sumMap X U V hcover n) :=
    (exact_middle X U V hcover n).mono_g ((hz n).eq_of_src _ _)
  have : Epi (sumMap X U V hcover n) := by
    cases n with
    | zero => exact sumMap_zero_epi X U V hcover
    | succ n => exact (exact_right X U V hcover n).epi_f ((hz n).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

def disjointHomologyIso (X : TopCat.{0}) (U V : Set X)
    (hcover : ∀ x : X, x ∈ interior U ∨ x ∈ interior V)
    (hd : Disjoint U V) (n : ℕ) : homology U n ⊞ homology V n ≅ homology X n := by
  have := disjoint_sumMap_isIso X U V hcover hd n
  exact asIso (sumMap X U V hcover n)

end WP.Topology.RationalMayerVietoris
