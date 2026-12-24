import Papers.WP.Proof.AlgebraicGeometry.ActualPrincipalCartierFibreEquations
import Papers.WP.Proof.AlgebraicGeometry.ActualCartierCutCycleCover

/-! The two actual coordinate fibres give the very same cycles as the
global construction from their regular local Cartier equations. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents

namespace WP.AlgebraicGeometry

universe u

variable {K : Type u} [Field K] {X D : Scheme.{u}}

/-- The scheme cut out by the actual defining ideal of a finite closed
subscheme is finite over the same field. -/
theorem actualClosedSubscheme_kernel_cut_finite (i : D ⟶ X) [IsClosedImmersion i]
    (p : X ⟶ Spec (CommRingCat.of K)) [IsFinite (i ≫ p)] :
    IsFinite (i.ker.subschemeι ≫ p) := by
  apply (MorphismProperty.cancel_left_of_respectsIso (P := @IsFinite) i.toImage _).mp
  rw [← Category.assoc]
  exact i.toImage_imageι.symm ▸ (inferInstance : IsFinite (i ≫ p))

private theorem intrinsicCycle_iso_pushforward {Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of K)) [IsFinite q] (e : D ⟶ Y) [IsIso e] :
    actualProperCyclePushforward e (actualFiniteSchemeFundamentalCycle (e ≫ q)) =
      actualFiniteSchemeFundamentalCycle q := by
  have he : Function.Surjective e := (TopCat.homeoOfIso (asIso e.base)).surjective
  ext y
  rw [actualFiniteSchemeFundamentalCycle_open_restrict q e y]
  exact Function.locallyFinsuppWithin.restrict_eqOn (actualFiniteSchemeFundamentalCycle q)
    (Set.subset_univ (Set.range e)) (he y)

/-- A finite closed immersion and the subscheme of its actual kernel ideal
give the same ambient cycle, including all nilpotent multiplicities. -/
theorem actualFiniteClosedSubschemeCycle_eq_kernel_cut (i : D ⟶ X) [IsClosedImmersion i]
    (p : X ⟶ Spec (CommRingCat.of K)) [IsFinite (i ≫ p)] :
    letI : IsFinite (i.ker.subschemeι ≫ p) := actualClosedSubscheme_kernel_cut_finite i p
    actualFiniteClosedSubschemeCycle i p = actualFiniteClosedSubschemeCycle i.ker.subschemeι p := by
  let j := i.ker.subschemeι
  let : IsFinite (j ≫ p) := actualClosedSubscheme_kernel_cut_finite i p
  let e := i.toImage
  let : IsIso e := inferInstanceAs (IsIso i.toImage)
  have he : e ≫ j = i := i.toImage_imageι
  have hc : actualFiniteSchemeFundamentalCycle (e ≫ j ≫ p) =
      actualFiniteSchemeFundamentalCycle (i ≫ p) := by
    ext x
    rfl
  have hpush (f g : D ⟶ X) [IsProper f] [IsProper g] (h : f = g) :
      actualProperCyclePushforward f = actualProperCyclePushforward g := by
    subst g
    rfl
  change actualProperCyclePushforward i (actualFiniteSchemeFundamentalCycle (i ≫ p)) =
    actualProperCyclePushforward j (actualFiniteSchemeFundamentalCycle (j ≫ p))
  rw [← hc, ← intrinsicCycle_iso_pushforward (j ≫ p) e, actualProperCyclePushforward_comp,
    hpush _ _ he]

variable {k : Type} [Field k] {C : Scheme.{0}}

/-- On the original finite flat source of the projective line, the cycle from
the actual local equations of either coordinate computes the genuine fibre
cycle. This directly connects the Cartier line equations with the degree formula. -/
theorem actualProjectiveLineCoordinateFibreCycle_eq_cycleFromEquations
    (f : C ⟶ projectiveLine k) [IsFinite f] (b : Bool) :
    let i := pullback.fst f (actualProjectiveLineCoordinateZero k b)
    let p := f ≫ lineStructureMorphism k
    letI : IsClosedImmersion i :=
      MorphismProperty.pullback_fst (P := @IsClosedImmersion) f _ inferInstance
    letI : IsFinite (i.ker.subschemeι ≫ p) := actualClosedSubscheme_kernel_cut_finite i p
    ∀ {ι : Type} (U : ι → C.affineOpens) (t : ∀ a, Γ(C, U a))
      (h : ∀ a, i.ker.ideal (U a) = Ideal.span {t a}) (hU : ∀ x : C, ∃ a, x ∈ (U a).1),
      actualProjectiveLineCoordinateFibreCycle f b =
        actualCartierCutCycleFromCharts i.ker p U t h hU := by
  let i := pullback.fst f (actualProjectiveLineCoordinateZero k b)
  let p := f ≫ lineStructureMorphism k
  let : IsClosedImmersion i :=
    MorphismProperty.pullback_fst (P := @IsClosedImmersion) f _ inferInstance
  let : IsFinite (i.ker.subschemeι ≫ p) := actualClosedSubscheme_kernel_cut_finite i p
  change ∀ {ι : Type} (U : ι → C.affineOpens) (t : ∀ a, Γ(C, U a))
    (h : ∀ a, i.ker.ideal (U a) = Ideal.span {t a}) (hU : ∀ x : C, ∃ a, x ∈ (U a).1),
    actualFiniteClosedSubschemeCycle i p = actualCartierCutCycleFromCharts i.ker p U t h hU
  intro ι U t h hU
  rw [actualCartierCutCycleFromCharts_eq_pushforward,
    actualFiniteClosedSubschemeCycle_eq_kernel_cut]

end WP.AlgebraicGeometry
