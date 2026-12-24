import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteSchemeFundamentalCycle

/-! A finite closed subscheme gives an ambient zero cycle. Its actual open
base changes supply the coefficients on every chart, including nonreduced cuts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set

namespace WP.AlgebraicGeometry

universe u
variable {K : Type u} [Field K] {X Z U : Scheme.{u}}

/-- The ambient zero cycle of a finite closed subscheme, including its scheme
multiplicities. This applies to the zero subscheme of a regular section when
that subscheme is finite over the ground field. -/
def actualFiniteClosedSubschemeCycle (i : Z ⟶ X) [IsClosedImmersion i]
    (p : X ⟶ Spec (CommRingCat.of K)) [IsFinite (i ≫ p)] : AlgebraicCycle X ℤ :=
  actualProperCyclePushforward i (actualFiniteSchemeFundamentalCycle (i ≫ p))

/-- The ambient cycle has closed support. -/
theorem actualFiniteClosedSubschemeCycle_closed_support (i : Z ⟶ X) [IsClosedImmersion i]
    (p : X ⟶ Spec (CommRingCat.of K)) [IsFinite (i ≫ p)] :
    ∀ x ∈ Function.support (actualFiniteClosedSubschemeCycle i p), IsClosed ({x} : Set X) :=
  actualProperCyclePushforward_closed_support i _
    (actualFiniteSchemeFundamentalCycle_closed_support (i ≫ p))

private theorem pushforward_of_injective_apply (i : Z ⟶ X) [IsProper i]
    (hi : Function.Injective i) (c : AlgebraicCycle Z ℤ) (z : Z) :
    actualProperCyclePushforward i c (i z) = c z * (i.residueDegree z : ℤ) := by
  classical
  have hpre : i ⁻¹' {i z} = {z} := by
    ext z'
    exact hi.eq_iff
  change AlgebraicCycle.map i (fun _ => ()) (fun _ => ()) c (i z) = _
  rw [AlgebraicCycle.map, Function.locallyFinsupp.map_apply, hpre, finsum_mem_singleton]
  simp only [AlgebraicCycle.mapCoeff, ite_true]

private theorem pushforward_apply_off_range (i : Z ⟶ X) [IsProper i]
    (c : AlgebraicCycle Z ℤ) (x : X) (hx : x ∉ Set.range i) :
    actualProperCyclePushforward i c x = 0 := by
  have hpre : i ⁻¹' {x} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    exact hx ⟨z, hz⟩
  change AlgebraicCycle.map i (fun _ => ()) (fun _ => ()) c x = _
  rw [AlgebraicCycle.map, Function.locallyFinsupp.map_apply, hpre, finsum_mem_empty]

/-- The actual pullback of the cut along an open chart remains finite over the ground
field, because it is an open subscheme of the finite cut. -/
theorem actualFiniteClosedSubscheme_open_finite (i : Z ⟶ X)
    (p : X ⟶ Spec (CommRingCat.of K)) [IsFinite (i ≫ p)] (j : U ⟶ X)
    [IsOpenImmersion j] : IsFinite (pullback.snd i j ≫ j ≫ p) := by
  let : IsOpenImmersion (pullback.fst i j) :=
    MorphismProperty.pullback_fst (P := @IsOpenImmersion) i j inferInstance
  let : IsClosedImmersion (pullback.fst i j) :=
    actualFiniteSchemeOpen_isClosedImmersion (i ≫ p) (pullback.fst i j)
  rw [← Category.assoc, ← pullback.condition, Category.assoc]
  infer_instance

/-- An actual open chart computes each coefficient of the global cycle by the
scheme-theoretic pullback of the finite closed subscheme. -/
theorem actualFiniteClosedSubschemeCycle_open (i : Z ⟶ X) [IsClosedImmersion i]
    (p : X ⟶ Spec (CommRingCat.of K)) [IsFinite (i ≫ p)] (j : U ⟶ X)
    [IsOpenImmersion j] (x : U) :
    letI : IsClosedImmersion (pullback.snd i j) :=
      MorphismProperty.pullback_snd (P := @IsClosedImmersion) i j inferInstance
    letI : IsFinite (pullback.snd i j ≫ j ≫ p) := actualFiniteClosedSubscheme_open_finite i p j
    actualFiniteClosedSubschemeCycle (pullback.snd i j) (j ≫ p) x =
      actualFiniteClosedSubschemeCycle i p (j x) := by
  classical
  dsimp only
  let a := pullback.fst i j
  let b := pullback.snd i j
  let : IsOpenImmersion a := MorphismProperty.pullback_fst (P := @IsOpenImmersion) i j inferInstance
  let : IsClosedImmersion b :=
    MorphismProperty.pullback_snd (P := @IsClosedImmersion) i j inferInstance
  let : IsClosedImmersion a := actualFiniteSchemeOpen_isClosedImmersion (i ≫ p) a
  let : IsFinite (b ≫ j ≫ p) := actualFiniteClosedSubscheme_open_finite i p j
  let : IsFinite (a ≫ i ≫ p) := inferInstance
  let c := actualFiniteSchemeFundamentalCycle (i ≫ p)
  let d := actualFiniteSchemeFundamentalCycle (b ≫ j ≫ p)
  change actualProperCyclePushforward b d x = actualProperCyclePushforward i c (j x)
  have hcomm : a ≫ i = b ≫ j := pullback.condition
  have hcomm_point (t : ↥(pullback i j : Scheme.{u})) : i (a t) = j (b t) :=
    congrArg (fun k : pullback i j ⟶ X => k t) hcomm
  by_cases hx : j x ∈ Set.range i
  · obtain ⟨z, hz⟩ := hx
    obtain ⟨t, ht₁, ht₂⟩ := Scheme.Pullback.exists_preimage_pullback z x hz
    change a t = z at ht₁
    change b t = x at ht₂
    have hres : (a ≫ i).residueDegree t = (b ≫ j).residueDegree t :=
      congrArg (fun k : pullback i j ⟶ X => k.residueDegree t) hcomm
    simp only [actualResidueDegree_comp, actualResidueDegree_openImmersion,
      mul_one, one_mul] at hres
    rw [← ht₂, ← hcomm_point, pushforward_of_injective_apply b b.isClosedEmbedding.injective,
      pushforward_of_injective_apply i i.isClosedEmbedding.injective, hres]
    congr 1
    change actualFiniteSchemeFundamentalCycle (a ≫ i ≫ p) t =
      actualFiniteSchemeFundamentalCycle (i ≫ p) (a t)
    exact actualFiniteSchemeFundamentalCycle_open_coefficient (i ≫ p) a t
  · have hu : x ∉ Set.range b := by
      rintro ⟨t, rfl⟩
      exact hx ⟨a t, hcomm_point t⟩
    rw [pushforward_apply_off_range b d x hu, pushforward_apply_off_range i c (j x) hx]

/-- Over a proper ambient scheme, the global zero cycle of the closed subscheme
has degree equal to the rank of that subscheme over the ground field. -/
theorem actualFiniteClosedSubschemeCycle_degree (i : Z ⟶ X) [IsClosedImmersion i]
    (p : X ⟶ Spec (CommRingCat.of K)) [IsProper p] [IsFinite (i ≫ p)] [Flat (i ≫ p)]
    (y : Spec (CommRingCat.of K)) :
    actualProperCycleDegree p (actualFiniteClosedSubschemeCycle i p) =
      ((i ≫ p).finrank y : ℤ) := by
  rw [actualFiniteClosedSubschemeCycle, actualProperCycleDegree_pushforward,
    actualFiniteSchemeFundamentalCycle_degree]

end WP.AlgebraicGeometry
