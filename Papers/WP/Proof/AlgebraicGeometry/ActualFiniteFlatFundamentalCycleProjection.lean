import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteClosedSubschemeCycle
import Mathlib.RingTheory.RamificationInertia.Basic

/-! The canonical local-length cycles of finite field schemes satisfy the
coefficientwise finite-flat projection formula on affine charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set

namespace WP.AlgebraicGeometry

universe u

variable (K A B : Type u) [Field K] [CommRing A] [CommRing B]
variable [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B]

private theorem localLength_eq_ramificationIdx {S : Type u} [CommRing S] [Algebra K S]
    (q : Ideal S) [q.IsPrime] :
    (Module.length (Localization.AtPrime q) (Localization.AtPrime q)).toNat =
      q.ramificationIdx K := by
  have h : q.under K = ⊥ :=
    (eq_bot_or_eq_top (q.under K)).resolve_right (Ideal.IsPrime.ne_top inferInstance)
  rw [Ideal.ramificationIdx_def, h, Ideal.map_bot,
    (AlgEquiv.quotientBot (Localization.AtPrime q)
      (Localization.AtPrime q)).toLinearEquiv.length_eq]

private theorem affine_residueDegree_eq_inertiaDeg [Module.Finite K A]
    (x : Spec (CommRingCat.of B)) :
    (Spec.map (CommRingCat.ofHom (algebraMap A B))).residueDegree x = x.asIdeal.inertiaDeg A := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap A B))
  let y := f x
  let p := y.asIdeal
  let q := x.asIdeal
  let : q.LiesOver p := ⟨rfl⟩
  let := Localization.AtPrime.algebraOfLiesOver p q
  let : IsArtinianRing A := IsArtinianRing.of_finite K A
  let : p.IsMaximal := Ideal.IsPrime.isMaximal' (show p.IsPrime from inferInstance)
  let : Module.Finite K p.ResidueField := Module.Finite.trans (R := K) (A := A) _
  have hp : 0 < Module.finrank K p.ResidueField := Module.finrank_pos
  have hcomp : f ≫ actualAffineFieldMap K A = actualAffineFieldMap K B := by
    rw [actualAffineFieldMap, ← Spec.map_comp, actualAffineFieldMap]
    congr 2
    rw [← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq K A B]
  have hdeg :
      (f ≫ actualAffineFieldMap K A).residueDegree x = Module.finrank K q.ResidueField := by
    rw [hcomp]
    exact actualAffineFieldMap_residueDegree K B x
  rw [actualResidueDegree_comp, actualAffineFieldMap_residueDegree K A y] at hdeg
  apply Nat.eq_of_mul_eq_mul_left hp
  change Module.finrank K p.ResidueField * f.residueDegree x =
    Module.finrank K p.ResidueField * q.inertiaDeg A
  rw [hdeg, Ideal.inertiaDeg_eq p q, Module.finrank_mul_finrank]

private def affineFibreEquivPrimesOver (y : Spec (CommRingCat.of A)) :
    ((Spec.map (CommRingCat.ofHom (algebraMap A B))) ⁻¹' {y} : Set (Spec (CommRingCat.of B))) ≃
      y.asIdeal.primesOver B where
  toFun x := ⟨x.1.asIdeal, x.1.isPrime, ⟨(congrArg (fun z => z.asIdeal) x.2).symm⟩⟩
  invFun q := ⟨⟨q.1, inferInstance⟩, PrimeSpectrum.ext (Ideal.over_def q.1 y.asIdeal).symm⟩
  left_inv _ := Subtype.ext (PrimeSpectrum.ext rfl)
  right_inv _ := Subtype.ext rfl

/-- In a finite flat map, the pushforward of the actual source zero cycle has,
at each target point, the target's local length multiplied by the rank there. -/
theorem actualFiniteFieldFundamentalCycle_finiteFlat_projection [Module.Finite K A]
    [Module.Finite K B] [Module.Finite A B] [Module.Flat A B] (y : Spec (CommRingCat.of A)) :
    let f := Spec.map (CommRingCat.ofHom (algebraMap A B))
    letI : IsFinite f := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
    actualProperCyclePushforward f (actualFiniteFieldFundamentalCycle K B) y =
      actualFiniteFieldFundamentalCycle K A y * (f.finrank y : ℤ) := by
  classical
  dsimp only
  let f := Spec.map (CommRingCat.ofHom (algebraMap A B))
  let : IsFinite f := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  let : IsArtinianRing B := IsArtinianRing.of_finite K B
  let : Finite (Spec (CommRingCat.of B)) := inferInstanceAs (Finite (PrimeSpectrum B))
  let p := y.asIdeal
  let e := affineFibreEquivPrimesOver A B y
  let : Fintype (f ⁻¹' {y} : Set (Spec (CommRingCat.of B))) := Fintype.ofFinite _
  let : Finite (p.primesOver B) := Finite.of_equiv _ e
  let : Fintype (p.primesOver B) := Fintype.ofFinite _
  change AlgebraicCycle.map f (fun _ => ()) (fun _ => ())
    (actualFiniteFieldFundamentalCycle K B) y = _
  simp only [AlgebraicCycle.map, Function.locallyFinsupp.map_apply, AlgebraicCycle.mapCoeff,
    ite_true]
  rw [finsum_mem_eq_toFinset_sum,
    Finset.sum_subtype (p := fun x => x ∈ f ⁻¹' {y}) _ (by simp), ← e.symm.sum_comp]
  have hterm (q : p.primesOver B) :
      actualFiniteFieldFundamentalCycle K B (e.symm q) *
        (f.residueDegree (e.symm q) : ℤ) =
      (p.ramificationIdx K : ℤ) * (q.1.ramificationIdx A * q.1.inertiaDeg A : ℕ) := by
    change ((Module.length (Localization.AtPrime q.1) (Localization.AtPrime q.1)).toNat : ℤ) *
      (f.residueDegree (e.symm q) : ℤ) = _
    rw [localLength_eq_ramificationIdx K q.1, Ideal.ramificationIdx_tower (R := K) p q.1,
      affine_residueDegree_eq_inertiaDeg K A B]
    push_cast
    exact mul_assoc _ _ _
  simp only [hterm, ← Finset.mul_sum]
  rw [← Nat.cast_sum, Ideal.sum_ramification_inertia_eq_finrank_fiber,
    Ideal.finrank_fiber_eq_rankAtStalk, Scheme.Hom.finrank_SpecMap_algebraMap]
  congr 1
  exact congrArg (fun n : ℕ => (n : ℤ)) (localLength_eq_ramificationIdx K p).symm


variable {K} {X Y : Scheme.{u}}

private theorem pushforward_iso_apply (j : X ⟶ Y) [IsIso j] (c : AlgebraicCycle X ℤ) (x : X) :
    actualProperCyclePushforward j c (j x) = c x := by
  classical
  have hpre : j ⁻¹' {j x} = {x} := by
    ext z
    exact j.isOpenEmbedding.injective.eq_iff
  change AlgebraicCycle.map j (fun _ => ()) (fun _ => ()) c (j x) = _
  rw [AlgebraicCycle.map, Function.locallyFinsupp.map_apply, hpre, finsum_mem_singleton]
  simp only [AlgebraicCycle.mapCoeff, ite_true, actualResidueDegree_openImmersion j x,
    Nat.cast_one, mul_one]

private theorem affine_implementation_cycle {S : Type u} [CommRing S] [Algebra K S]
    [Module.Finite K S] (j : Spec (CommRingCat.of S) ⟶ X) [IsIso j]
    (p : X ⟶ Spec (CommRingCat.of K)) [IsFinite p] :
    actualProperCyclePushforward j (actualFiniteFieldFundamentalCycle K S) =
      actualFiniteSchemeFundamentalCycle p := by
  have hc : actualFiniteFieldFundamentalCycle K S = actualFiniteSchemeFundamentalCycle (j ≫ p) := by
    rw [← actualFiniteSchemeFundamentalCycle_affine]
    ext x
    rfl
  rw [hc]
  ext y
  have hj : Function.Surjective j := (TopCat.homeoOfIso (asIso j.base)).surjective
  obtain ⟨x, rfl⟩ := hj y
  rw [pushforward_iso_apply]
  exact actualFiniteSchemeFundamentalCycle_open_coefficient p j x

/-- Coefficientwise projection for the intrinsic cycles of actual finite schemes.
The rank can vary between connected components of the base. -/
theorem actualFiniteSchemeFundamentalCycle_finiteFlat_projection (p : Y ⟶ Spec (CommRingCat.of K))
    [IsFinite p] (f : X ⟶ Y) [IsFinite f] [Flat f] (y : Y) :
    actualProperCyclePushforward f (actualFiniteSchemeFundamentalCycle (f ≫ p)) y =
      actualFiniteSchemeFundamentalCycle p y * (f.finrank y : ℤ) := by
  let : IsAffine Y := isAffine_of_isAffineHom p
  let : IsAffine X := isAffine_of_isAffineHom f
  let R := Γ(Y, ⊤)
  let S := Γ(X, ⊤)
  let r : CommRingCat.of K ⟶ R := (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ p.appTop
  let : Algebra K R := r.hom.toAlgebra
  let : Algebra R S := f.appTop.hom.toAlgebra
  let : Algebra K S := (r ≫ f.appTop).hom.toAlgebra
  let : IsScalarTower K R S := IsScalarTower.of_algebraMap_eq' rfl
  have hr : r.hom.Finite := p.finite_appTop.comp
    (.of_surjective _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).inv).surjective)
  let : Module.Finite K R := hr
  let : Module.Finite R S := f.finite_appTop
  let : Module.Finite K S := Module.Finite.trans (R := K) (A := R) S
  let : Module.Flat R S := f.flat_appTop
  let a := X.isoSpec.inv
  let b := Y.isoSpec.inv
  let g := Spec.map f.appTop
  let : IsIso a := inferInstanceAs (IsIso X.isoSpec.inv)
  let : IsIso b := inferInstanceAs (IsIso Y.isoSpec.inv)
  let : IsFinite g := (IsFinite.SpecMap_iff _).mpr f.finite_appTop
  have hcomm : a ≫ f = g ≫ b := (Scheme.isoSpec_inv_naturality f).symm
  have hpb : IsPullback a g f b := IsPullback.of_horiz_isIso ⟨hcomm⟩
  have hX := affine_implementation_cycle (K := K) a (f ≫ p)
  have hY := affine_implementation_cycle (K := K) b p
  have hpush (m n : Spec S ⟶ Y) [IsProper m] [IsProper n] (h : m = n)
      (c : AlgebraicCycle (Spec S) ℤ) :
      actualProperCyclePushforward m c = actualProperCyclePushforward n c := by
    subst n
    rfl
  have hb : Function.Surjective b := (TopCat.homeoOfIso (asIso b.base)).surjective
  obtain ⟨z, rfl⟩ := hb y
  rw [← hX, ← hY, actualProperCyclePushforward_comp, hpush _ _ hcomm,
    ← actualProperCyclePushforward_comp, pushforward_iso_apply, pushforward_iso_apply,
    ← Scheme.Hom.finrank_of_isPullback a g f b hpb]
  exact actualFiniteFieldFundamentalCycle_finiteFlat_projection K R S z


/-- At constant rank, the degree of the source fundamental cycle scales by that rank. -/
theorem actualFiniteSchemeFundamentalCycle_finiteFlat_degree (p : Y ⟶ Spec (CommRingCat.of K))
    [IsFinite p] (f : X ⟶ Y) [IsFinite f] [Flat f] (n : ℕ) (h : ∀ y, f.finrank y = n) :
    actualProperCycleDegree (f ≫ p) (actualFiniteSchemeFundamentalCycle (f ≫ p)) =
      (n : ℤ) * actualProperCycleDegree p (actualFiniteSchemeFundamentalCycle p) := by
  rw [← actualProperCycleDegree_pushforward]
  have hf : actualProperCyclePushforward f (actualFiniteSchemeFundamentalCycle (f ≫ p)) =
      (n : ℤ) • actualFiniteSchemeFundamentalCycle p := by
    ext y
    rw [actualFiniteSchemeFundamentalCycle_finiteFlat_projection, h]
    change _ = (n : ℤ) * actualFiniteSchemeFundamentalCycle p y
    exact mul_comm _ _
  rw [hf, map_zsmul]
  simp

variable {V Z : Scheme.{u}}

private theorem actualFiniteClosedSubscheme_pullback_finite
    (i : Z ⟶ Y) (p : Y ⟶ Spec (CommRingCat.of K)) [IsFinite (i ≫ p)]
    (g : V ⟶ Y) [IsFinite g] : IsFinite (pullback.fst g i ≫ g ≫ p) := by
  let : IsFinite (pullback.snd g i) :=
    MorphismProperty.pullback_snd (P := @IsFinite) g i inferInstance
  rw [← Category.assoc, pullback.condition, Category.assoc]
  infer_instance

/-- The actual inverse image of a finite closed subscheme under a constant-rank
finite flat cover has its canonical cycle degree multiplied by the cover rank. -/
theorem actualFiniteClosedSubschemeCycle_pullback_degree (i : Z ⟶ Y) [IsClosedImmersion i]
    (p : Y ⟶ Spec (CommRingCat.of K)) [IsProper p] [IsFinite (i ≫ p)]
    (g : V ⟶ Y) [IsFinite g] [Flat g] (n : ℕ) (hn : ∀ y, g.finrank y = n) :
    letI : IsClosedImmersion (pullback.fst g i) :=
      MorphismProperty.pullback_fst (P := @IsClosedImmersion) g i inferInstance
    letI : IsFinite (pullback.fst g i ≫ g ≫ p) :=
      actualFiniteClosedSubscheme_pullback_finite i p g
    actualProperCycleDegree (g ≫ p) (actualFiniteClosedSubschemeCycle (pullback.fst g i) (g ≫ p)) =
      (n : ℤ) * actualProperCycleDegree p (actualFiniteClosedSubschemeCycle i p) := by
  let a := pullback.fst g i
  let b := pullback.snd g i
  let : IsClosedImmersion a :=
    MorphismProperty.pullback_fst (P := @IsClosedImmersion) g i inferInstance
  let : IsFinite b := MorphismProperty.pullback_snd (P := @IsFinite) g i inferInstance
  let : Flat b := MorphismProperty.pullback_snd (P := @Flat) g i inferInstance
  let : IsFinite (a ≫ g ≫ p) := actualFiniteClosedSubscheme_pullback_finite i p g
  have hcomm : a ≫ g ≫ p = b ≫ i ≫ p := by
    rw [← Category.assoc, ← Category.assoc, pullback.condition]
  have hcongr (r s : (pullback g i : Scheme.{u}) ⟶ Spec (CommRingCat.of K))
      [IsFinite r] [IsFinite s] (e : r = s) :
      actualProperCycleDegree r (actualFiniteSchemeFundamentalCycle r) =
        actualProperCycleDegree s (actualFiniteSchemeFundamentalCycle s) := by
    subst s
    rfl
  rw [actualFiniteClosedSubschemeCycle, actualProperCycleDegree_pushforward,
    actualFiniteClosedSubschemeCycle, actualProperCycleDegree_pushforward, hcongr _ _ hcomm]
  apply actualFiniteSchemeFundamentalCycle_finiteFlat_degree (i ≫ p) b n
  intro z
  rw [Scheme.Hom.finrank_pullback_snd, hn]

end WP.AlgebraicGeometry
