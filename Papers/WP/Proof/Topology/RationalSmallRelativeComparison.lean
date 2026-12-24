import Papers.WP.Proof.Topology.RationalSmallCoverExact

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped Simplicial

namespace WP.Topology.RationalSingularChains
variable {S : SSet.{0}} (A B : S.Subcomplex)

abbrev intersectionPair : SSetPair.{0} :=
  SSetPair.of (SSet.Subcomplex.homOfLE (show A ⊓ B ≤ B from inf_le_right))

abbrev unionPair : SSetPair.{0} :=
  SSetPair.of (SSet.Subcomplex.homOfLE (show A ≤ A ⊔ B from le_sup_left))

def relativeUnionMap : intersectionPair A B ⟶ unionPair A B :=
  SSetPair.homMk (SSet.Subcomplex.homOfLE inf_le_left)
    (SSet.Subcomplex.homOfLE le_sup_right) (by rfl)

abbrev unionRelative : ChainComplex (ModuleCat ℚ) ℕ :=
  (unionPair A B).chainComplex coefficient

abbrev relativeForward :
    (intersectionPair A B).chainComplex coefficient ⟶ unionRelative A B :=
  SSetPair.chainComplexMap (relativeUnionMap A B) coefficient

@[reassoc] lemma relativeForward_π :
    (intersectionPair A B).chainComplexπ coefficient ≫ relativeForward A B =
      subMap (show B ≤ A ⊔ B from le_sup_right) ≫
        (unionPair A B).chainComplexπ coefficient :=
  (((SSetPair.chainComplexFunctorπ (ModuleCat ℚ)).app coefficient).naturality
    (relativeUnionMap A B)).symm

private lemma cone_condition :
    signedDiag A B ≫ biprod.desc 0 ((intersectionPair A B).chainComplexπ coefficient) = 0 := by
  have h : subMap (show A ⊓ B ≤ B from inf_le_right) ≫
      (intersectionPair A B).chainComplexπ coefficient = 0 :=
    (intersectionPair A B).chainComplex_condition coefficient
  simp [signedDiag, biprod.lift_desc, h]

/-- A map out of the actual union chains, constructed from their proved cokernel. -/
def unionDesc : chains (A ⊔ B : S.Subcomplex) ⟶
    (intersectionPair A B).chainComplex coefficient :=
  (cover_shortExact A B).gIsCokernel.desc
    (CokernelCofork.ofπ (biprod.desc 0 ((intersectionPair A B).chainComplexπ coefficient))
      (cone_condition A B))

@[reassoc] lemma coverSum_unionDesc :
    coverSum A B ≫ unionDesc A B =
      biprod.desc 0 ((intersectionPair A B).chainComplexπ coefficient) :=
  (cover_shortExact A B).gIsCokernel.fac _ WalkingParallelPair.one

@[reassoc] lemma subMap_unionDesc_left :
    subMap (show A ≤ A ⊔ B from le_sup_left) ≫ unionDesc A B = 0 := by
  rw [← inl_coverSum, Category.assoc, coverSum_unionDesc]
  simp

@[reassoc] lemma subMap_unionDesc_right :
    subMap (show B ≤ A ⊔ B from le_sup_right) ≫ unionDesc A B =
      (intersectionPair A B).chainComplexπ coefficient := by
  rw [← inr_coverSum, Category.assoc, coverSum_unionDesc]
  simp

def relativeBackward : unionRelative A B ⟶
    (intersectionPair A B).chainComplex coefficient :=
  ((unionPair A B).isColimitCokernelCoforkChainComplex coefficient).desc
    (CokernelCofork.ofπ (unionDesc A B) (subMap_unionDesc_left A B))

@[reassoc] lemma relativeBackward_π :
    (unionPair A B).chainComplexπ coefficient ≫ relativeBackward A B = unionDesc A B :=
  ((unionPair A B).isColimitCokernelCoforkChainComplex coefficient).fac _
    WalkingParallelPair.one

lemma forward_backward : relativeForward A B ≫ relativeBackward A B = 𝟙 _ := by
  apply (cancel_epi ((intersectionPair A B).chainComplexπ coefficient)).mp
  rw [← Category.assoc, relativeForward_π, Category.assoc, relativeBackward_π,
    subMap_unionDesc_right, Category.comp_id]

lemma unionDesc_forward :
    unionDesc A B ≫ relativeForward A B = (unionPair A B).chainComplexπ coefficient := by
  let : Epi (coverSum A B) :=
    HomologicalComplex.epi_of_epi_f _ (fun n => coverSum_degree_epi A B n)
  apply (cancel_epi (coverSum A B)).mp
  rw [← Category.assoc, coverSum_unionDesc]
  apply biprod.hom_ext'
  · simp only [biprod.inl_desc_assoc, zero_comp, inl_coverSum_assoc]
    exact ((unionPair A B).chainComplex_condition coefficient).symm
  · simp only [biprod.inr_desc_assoc, inr_coverSum_assoc, relativeForward_π]

lemma backward_forward : relativeBackward A B ≫ relativeForward A B = 𝟙 _ := by
  apply (cancel_epi ((unionPair A B).chainComplexπ coefficient)).mp
  rw [← Category.assoc, relativeBackward_π, unionDesc_forward, Category.comp_id]

/-- Pure small-chain quotient algebra, with both inverse maps actually proved. -/
def relativeUnionIso :
    (intersectionPair A B).chainComplex coefficient ≅ unionRelative A B where
  hom := relativeForward A B
  inv := relativeBackward A B
  hom_inv_id := forward_backward A B
  inv_hom_id := backward_forward A B


/-- The actual pair inside V, with no openness or cover hypotheses. -/
abbrev restrictedPair (X : TopCat.{0}) (U V : Set X) : TopPair.{0} :=
  TopPair.ofSubset (X := TopCat.of V) (fun v : V => v.val ∈ U)

def restrictedPairMap (X : TopCat.{0}) (U V : Set X) :
    restrictedPair X U V ⟶ TopPair.ofSubset U :=
  TopPair.ofHom (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)
    (TopCat.ofHom ⟨fun v => ⟨v.val.val, v.property⟩, by fun_prop⟩) (by ext; rfl)

def intersectionHomeomorph (X : TopCat.{0}) (U V : Set X) :
    (restrictedPair X U V).snd ≃ₜ ↥(U ∩ V) where
  toFun x := ⟨x.val.val, x.property, x.val.property⟩
  invFun x := ⟨⟨x.val, x.property.2⟩, x.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def intersectionSingularIso (X : TopCat.{0}) (U V : Set X) :
    TopCat.toSSet.obj (restrictedPair X U V).snd ≅
      (singularSubset X U ⊓ singularSubset X V : (TopCat.toSSet.obj X).Subcomplex).toSSet :=
  TopCat.toSSet.mapIso (TopCat.isoOfHomeo (intersectionHomeomorph X U V)) ≪≫
    RelativeSingular.singularImageIso (TopPair.ofSubset (U ∩ V)) ≪≫
    SSet.Subcomplex.eqToIso (singularSubset_inter X U V)

def restrictedSingularPairIso (X : TopCat.{0}) (U V : Set X) :
    RelativeSingular.singularPair (restrictedPair X U V) ≅
      intersectionPair (singularSubset X U) (singularSubset X V) :=
  MorphismProperty.Arrow.isoMk (intersectionSingularIso X U V)
    (RelativeSingular.singularImageIso (TopPair.ofSubset V)) (by
      ext Δ σ
      apply Subtype.ext
      rfl)

/-- The genuine original relative chains of (V,U∩V), isomorphic only to the small quotient. -/
def smallRelativeIso (X : TopCat.{0}) (U V : Set X) :
    RelativeSingular.chain (restrictedPair X U V) ≅
      unionRelative (singularSubset X U) (singularSubset X V) :=
  ((SSetPair.chainComplexFunctor (ModuleCat ℚ)).obj coefficient).mapIso
    (restrictedSingularPairIso X U V) ≪≫
    relativeUnionIso (singularSubset X U) (singularSubset X V)

private lemma original_condition (X : TopCat.{0}) (U V : Set X) :
    subMap (show singularSubset X U ≤ singularSubset X U ⊔ singularSubset X V
      from le_sup_left) ≫
      (inclusion (singularSubset X U ⊔ singularSubset X V) ≫
        RelativeSingular.chainπ (TopPair.ofSubset U)) = 0 := by
  rw [← Category.assoc, subMap_inclusion]
  have hh : inclusion (singularSubset X U) =
      (subsetImageChainIso X U).inv ≫ RelativeSingular.inclusionChain (TopPair.ofSubset U) := by
    rw [← subsetImageChainIso_inclusion, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  rw [hh, Category.assoc, RelativeSingular.inclusionChain_comp_chainπ, comp_zero]

/-- The comparison to the full original relative chain, with no IsIso/QuasiIso claim. -/
def smallToOriginal (X : TopCat.{0}) (U V : Set X) :
    unionRelative (singularSubset X U) (singularSubset X V) ⟶
      RelativeSingular.chain (TopPair.ofSubset U) :=
  ((unionPair (singularSubset X U) (singularSubset X V)).isColimitCokernelCoforkChainComplex
    coefficient).desc (CokernelCofork.ofπ
      (inclusion (singularSubset X U ⊔ singularSubset X V) ≫
        RelativeSingular.chainπ (TopPair.ofSubset U)) (original_condition X U V))

@[reassoc] lemma smallToOriginal_π (X : TopCat.{0}) (U V : Set X) :
    (unionPair (singularSubset X U) (singularSubset X V)).chainComplexπ coefficient ≫
      smallToOriginal X U V =
        inclusion (singularSubset X U ⊔ singularSubset X V) ≫
          RelativeSingular.chainπ (TopPair.ofSubset U) :=
  ((unionPair (singularSubset X U) (singularSubset X V)).isColimitCokernelCoforkChainComplex
    coefficient).fac _ WalkingParallelPair.one

@[reassoc] lemma smallRelativeIso_π (X : TopCat.{0}) (U V : Set X) :
    RelativeSingular.chainπ (restrictedPair X U V) ≫ (smallRelativeIso X U V).hom =
      (subsetImageChainIso X V).hom ≫
        subMap (show singularSubset X V ≤ singularSubset X U ⊔ singularSubset X V
          from le_sup_right) ≫
        (unionPair (singularSubset X U) (singularSubset X V)).chainComplexπ coefficient := by
  have h := (((SSetPair.chainComplexFunctorπ (ModuleCat ℚ)).app coefficient).naturality
    (restrictedSingularPairIso X U V).hom).symm
  change RelativeSingular.chainπ (restrictedPair X U V) ≫
      SSetPair.chainComplexMap (restrictedSingularPairIso X U V).hom coefficient =
    (subsetImageChainIso X V).hom ≫
      (intersectionPair (singularSubset X U) (singularSubset X V)).chainComplexπ coefficient at h
  calc
    _ = (RelativeSingular.chainπ (restrictedPair X U V) ≫
        SSetPair.chainComplexMap (restrictedSingularPairIso X U V).hom coefficient) ≫
        relativeForward (singularSubset X U) (singularSubset X V) := by rfl
    _ = ((subsetImageChainIso X V).hom ≫
        (intersectionPair (singularSubset X U) (singularSubset X V)).chainComplexπ
          coefficient) ≫ relativeForward (singularSubset X U) (singularSubset X V) := by rw [h]
    _ = _ := by rw [Category.assoc, relativeForward_π]

/-- The resulting map is exactly the original TopPair-induced relative chain map. -/
lemma smallRelative_factorization (X : TopCat.{0}) (U V : Set X) :
    (smallRelativeIso X U V).hom ≫ smallToOriginal X U V =
      RelativeSingular.chainMap (restrictedPairMap X U V) := by
  apply (cancel_epi (RelativeSingular.chainπ (restrictedPair X U V))).mp
  calc
    _ = ((subsetImageChainIso X V).hom ≫
        subMap (show singularSubset X V ≤ singularSubset X U ⊔ singularSubset X V
          from le_sup_right) ≫
        (unionPair (singularSubset X U) (singularSubset X V)).chainComplexπ coefficient) ≫
        smallToOriginal X U V := by rw [← Category.assoc, smallRelativeIso_π]
    _ = (subsetImageChainIso X V).hom ≫
        subMap (show singularSubset X V ≤ singularSubset X U ⊔ singularSubset X V
          from le_sup_right) ≫
        (inclusion (singularSubset X U ⊔ singularSubset X V) ≫
          RelativeSingular.chainπ (TopPair.ofSubset U)) := by
      simp only [Category.assoc, smallToOriginal_π]
    _ = ((subsetImageChainIso X V).hom ≫ inclusion (singularSubset X V)) ≫
        RelativeSingular.chainπ (TopPair.ofSubset U) := by
      simpa only [Category.assoc] using congrArg
        (fun k : chains (singularSubset X V) ⟶ chains (TopCat.toSSet.obj X) =>
          ((subsetImageChainIso X V).hom ≫ k) ≫ RelativeSingular.chainπ (TopPair.ofSubset U))
        (subMap_inclusion
          (show singularSubset X V ≤ singularSubset X U ⊔ singularSubset X V from le_sup_right))
    _ = _ := by
      rw [subsetImageChainIso_inclusion]
      exact RelativeSingular.chainπ_naturality (restrictedPairMap X U V)

end WP.Topology.RationalSingularChains
