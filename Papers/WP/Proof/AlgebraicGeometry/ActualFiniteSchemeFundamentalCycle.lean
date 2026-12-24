import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteFieldOpenCycleRestriction

/-! The intrinsic zero cycle of a finite field scheme uses its actual scheme stalks.
Its restrictions to opens are compatible as cycles and its degree is the scheme rank. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set

namespace WP.AlgebraicGeometry

universe u
variable {K : Type u} [Field K] {X Y : Scheme.{u}}

private theorem length_ringIso {R S : CommRingCat.{u}} (e : R ≅ S) :
    Module.length R R = Module.length S S := by
  let : Algebra R S := e.hom.hom.toAlgebra
  have hbij : Function.Bijective (algebraMap R S) := ConcreteCategory.bijective_of_isIso e.hom
  let j : R ≃ₐ[R] S := AlgEquiv.ofBijective (Algebra.ofId R S) hbij
  exact j.toLinearEquiv.length_eq.trans (Module.length_eq_of_surjective hbij.surjective)

private theorem artinian_appTop_overField (f : X ⟶ Spec (CommRingCat.of K)) [IsFinite f] :
    IsArtinianRing Γ(X, ⊤) := by
  let B := Γ(X, ⊤)
  let r : CommRingCat.of K ⟶ B := (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f.appTop
  let : Algebra K B := r.hom.toAlgebra
  have hfinite : r.hom.Finite := f.finite_appTop.comp
    (.of_surjective _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).inv).surjective)
  let : Module.Finite K B := hfinite
  exact IsArtinianRing.of_finite K B

private theorem finite_overField_points (f : X ⟶ Spec (CommRingCat.of K)) [IsFinite f] :
    Finite X := by
  let : IsAffine X := isAffine_of_isAffineHom f
  let : IsArtinianRing Γ(X, ⊤) := artinian_appTop_overField f
  let : Finite (Spec Γ(X, ⊤)) := inferInstanceAs (Finite (PrimeSpectrum Γ(X, ⊤)))
  exact Finite.of_injective X.isoSpec.hom X.isoSpec.hom.isOpenEmbedding.injective

private theorem discrete_overField (f : X ⟶ Spec (CommRingCat.of K)) [IsFinite f] :
    DiscreteTopology X := by
  let : IsAffine X := isAffine_of_isAffineHom f
  let : IsArtinianRing Γ(X, ⊤) := artinian_appTop_overField f
  let : DiscreteTopology (Spec Γ(X, ⊤)) :=
    inferInstanceAs (DiscreteTopology (PrimeSpectrum Γ(X, ⊤)))
  exact X.isoSpec.hom.isOpenEmbedding.isEmbedding.discreteTopology

/-- The fundamental cycle on the actual scheme, with coefficients measured in its
structure-sheaf stalks. -/
def actualFiniteSchemeFundamentalCycle (f : X ⟶ Spec (CommRingCat.of K)) [IsFinite f] :
    AlgebraicCycle X ℤ where
  toFun x := (Module.length (X.presheaf.stalk x) (X.presheaf.stalk x)).toNat
  supportWithinDomain' := by simp
  supportLocallyFiniteWithinDomain' _ _ := by
    let : Finite X := finite_overField_points f
    exact ⟨Set.univ, Filter.univ_mem, Set.toFinite _⟩

@[simp]
theorem actualFiniteSchemeFundamentalCycle_apply (f : X ⟶ Spec (CommRingCat.of K)) [IsFinite f]
    (x : X) :
    actualFiniteSchemeFundamentalCycle f x =
      ((Module.length (X.presheaf.stalk x) (X.presheaf.stalk x)).toNat : ℤ) :=
  rfl

/-- The point underlying every coefficient is closed. -/
theorem actualFiniteSchemeFundamentalCycle_closed_support (f : X ⟶ Spec (CommRingCat.of K))
    [IsFinite f] :
    ∀ x ∈ Function.support (actualFiniteSchemeFundamentalCycle f), IsClosed ({x} : Set X) := by
  intro x _
  let : DiscreteTopology X := discrete_overField f
  exact isClosed_discrete _

/-- The intrinsic cycle of a finite affine scheme agrees with the localization formula. -/
theorem actualFiniteSchemeFundamentalCycle_affine {A : Type u} [CommRing A] [Algebra K A]
    [Module.Finite K A] :
    actualFiniteSchemeFundamentalCycle (actualAffineFieldMap K A) =
      actualFiniteFieldFundamentalCycle K A := by
  ext x
  exact congrArg (fun n : ENat => (n.toNat : ℤ)) (length_ringIso (Spec.stalkIso _ x))

/-- Every open subscheme of a finite field scheme is also a closed subscheme. -/
theorem actualFiniteSchemeOpen_isClosedImmersion (f : Y ⟶ Spec (CommRingCat.of K))
    [IsFinite f] (j : X ⟶ Y) [IsOpenImmersion j] : IsClosedImmersion j := by
  let : DiscreteTopology Y := discrete_overField f
  exact IsClosedImmersion.of_isPreimmersion j (isClosed_discrete _)

/-- The actual open-immersion stalk isomorphism preserves each coefficient. -/
theorem actualFiniteSchemeFundamentalCycle_open_coefficient
    (f : Y ⟶ Spec (CommRingCat.of K)) [IsFinite f] (j : X ⟶ Y) [IsOpenImmersion j]
    [IsFinite (j ≫ f)] (x : X) :
    actualFiniteSchemeFundamentalCycle (j ≫ f) x =
      actualFiniteSchemeFundamentalCycle f (j x) :=
  congrArg (fun n : ENat => (n.toNat : ℤ)) (length_ringIso (asIso (j.stalkMap x))).symm

/-- Open immersions preserve actual residue fields, so their residue degrees are one. -/
theorem actualResidueDegree_openImmersion (j : X ⟶ Y) [IsOpenImmersion j] (x : X) :
    j.residueDegree x = 1 := by
  let F := Y.residueField (j x)
  let E := X.residueField x
  let g := j.residueFieldMap x
  let : Algebra F E := g.hom.toAlgebra
  let i : F ≃ₐ[F] E := AlgEquiv.ofBijective (Algebra.ofId F E)
    (ConcreteCategory.bijective_of_isIso g)
  change Module.finrank F E = 1
  rw [← i.toLinearEquiv.finrank_eq, CommSemiring.finrank_self]

/-- Extending the intrinsic cycle of a finite open by zero gives the restriction of
the ambient cycle to that open. -/
theorem actualFiniteSchemeFundamentalCycle_open_restrict
    (f : Y ⟶ Spec (CommRingCat.of K)) [IsFinite f] (j : X ⟶ Y) [IsOpenImmersion j] (y : Y) :
    letI : IsClosedImmersion j := actualFiniteSchemeOpen_isClosedImmersion f j
    actualProperCyclePushforward j (actualFiniteSchemeFundamentalCycle (j ≫ f)) y =
      (actualFiniteSchemeFundamentalCycle f).restrict (subset_univ (Set.range j)) y := by
  classical
  dsimp only
  let : IsClosedImmersion j := actualFiniteSchemeOpen_isClosedImmersion f j
  have hinj := j.isOpenEmbedding.injective
  change AlgebraicCycle.map j (fun _ => ()) (fun _ => ())
    (actualFiniteSchemeFundamentalCycle (j ≫ f)) y =
      (actualFiniteSchemeFundamentalCycle f).restrict (subset_univ (Set.range j)) y
  rw [AlgebraicCycle.map, Function.locallyFinsupp.map_apply]
  by_cases hy : y ∈ Set.range j
  · obtain ⟨x, rfl⟩ := hy
    have hpre : j ⁻¹' {j x} = {x} := by
      ext z
      exact hinj.eq_iff
    rw [hpre, finsum_mem_singleton]
    simp only [AlgebraicCycle.mapCoeff, ite_true, actualResidueDegree_openImmersion j x,
      Nat.cast_one, mul_one]
    have hs : j x ∈ Set.range j := ⟨x, rfl⟩
    rw [Function.locallyFinsuppWithin.restrict_eqOn (actualFiniteSchemeFundamentalCycle f)
      (subset_univ (Set.range j)) hs]
    exact actualFiniteSchemeFundamentalCycle_open_coefficient f j x
  · have hpre : j ⁻¹' {y} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hy ⟨x, hx⟩
    rw [hpre, finsum_mem_empty]
    exact (Function.locallyFinsuppWithin.restrict_eqOn_compl
      (actualFiniteSchemeFundamentalCycle f) (subset_univ (Set.range j)) hy).symm

/-- The degree of the intrinsic cycle is the rank of the actual finite field morphism. -/
theorem actualFiniteSchemeFundamentalCycle_degree (f : X ⟶ Spec (CommRingCat.of K))
    [IsFinite f] [Flat f] (y : Spec (CommRingCat.of K)) :
    actualProperCycleDegree f (actualFiniteSchemeFundamentalCycle f) = (f.finrank y : ℤ) := by
  let : IsAffine X := isAffine_of_isAffineHom f
  let B := Γ(X, ⊤)
  let r : CommRingCat.of K ⟶ B := (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f.appTop
  let : Algebra K B := r.hom.toAlgebra
  have hr : r.hom.Finite := f.finite_appTop.comp
    (.of_surjective _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).inv).surjective)
  let : Module.Finite K B := hr
  let q := actualAffineFieldMap K B
  let : IsFinite q := actualAffineFieldMap_isFinite K B
  have hq : X.isoSpec.inv ≫ f = q := by
    rw [← Scheme.isoSpec_inv_naturality f, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
    rfl
  have hc : actualFiniteSchemeFundamentalCycle (X.isoSpec.inv ≫ f) =
      actualFiniteFieldFundamentalCycle K B := by
    ext x
    exact congrArg (fun n : ENat => (n.toNat : ℤ)) (length_ringIso (Spec.stalkIso _ x))
  have hi : actualProperCyclePushforward X.isoSpec.inv
      (actualFiniteSchemeFundamentalCycle (X.isoSpec.inv ≫ f)) =
      actualFiniteSchemeFundamentalCycle f := by
    ext y
    rw [actualFiniteSchemeFundamentalCycle_open_restrict f X.isoSpec.inv y]
    apply Function.locallyFinsuppWithin.restrict_eqOn
    refine ⟨X.isoSpec.hom y, ?_⟩
    rw [← Scheme.Hom.comp_apply]
    simp
  rw [← hi, hc, actualProperCycleDegree_pushforward]
  have hdegree (p p' : Spec B ⟶ Spec (CommRingCat.of K)) [IsProper p] [IsProper p']
      (h : p = p') :
      actualProperCycleDegree p (actualFiniteFieldFundamentalCycle K B) =
        actualProperCycleDegree p' (actualFiniteFieldFundamentalCycle K B) := by
    subst p'
    rfl
  rw [hdegree _ _ hq, actualFiniteFieldFundamentalCycle_degree]
  have hqrank : q.finrank y = Module.finrank K B := by
    change (Spec.map (CommRingCat.ofHom (algebraMap K B))).finrank y = _
    rw [Scheme.Hom.finrank_SpecMap_algebraMap, Module.rankAtStalk_eq_finrank_of_free]
    rfl
  rw [← hqrank, ← hq, Scheme.Hom.finrank_comp_left_of_isIso]

/-- The canonical zero-cycle degree of the actual residue fibre is the intrinsic rank. -/
theorem actualFiniteSchemeFundamentalCycle_fibre_degree (f : X ⟶ Y) [IsFinite f] [Flat f] (y : Y) :
    @actualProperCycleDegree _ (Y.residueField y) _
      (pullback.snd f (Y.fromSpecResidueField y))
      (MorphismProperty.pullback_snd (P := @IsProper) f _ inferInstance)
      (@actualFiniteSchemeFundamentalCycle (Y.residueField y) _ _
        (pullback.snd f (Y.fromSpecResidueField y))
        (MorphismProperty.pullback_snd (P := @IsFinite) f _ inferInstance)) =
      (f.finrank y : ℤ) := by
  let : IsFinite (pullback.snd f (Y.fromSpecResidueField y)) :=
    MorphismProperty.pullback_snd (P := @IsFinite) f _ inferInstance
  let : Flat (pullback.snd f (Y.fromSpecResidueField y)) :=
    MorphismProperty.pullback_snd (P := @Flat) f _ inferInstance
  rw [actualFiniteSchemeFundamentalCycle_degree _ default, Scheme.Hom.finrank_pullback_snd,
    Scheme.fromSpecResidueField_apply]

end WP.AlgebraicGeometry
