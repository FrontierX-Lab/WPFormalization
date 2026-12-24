import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteReducedSchemeRationalPoints
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Artinian
import Mathlib.RingTheory.Unramified.Field

/-! Finite reduced geometric fibres are unramified. In the proper case
the converse follows by the discrete topology on each affine chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Split

local notation:max "pt " K:max => Spec (CommRingCat.of K)

variable {X Y Z : Scheme.{0}} {ι : Type}

namespace Openness

variable {K : Type} [Field K]

theorem cover (f : X ⟶ Y) (h : ∀ x : X, ∃ (T : Scheme.{0}) (i : T ⟶ X),
    IsOpenImmersion i ∧ x ∈ Set.range i ∧ FormallyUnramified (i ≫ f)) :
    FormallyUnramified f := by
  choose T i hi hc hf using h
  let U : X.OpenCover := Scheme.Cover.mkOfCovers _ T i (fun x => ⟨x,hc x⟩) hi
  exact IsZariskiLocalAtSource.of_openCover (P := @FormallyUnramified) U hf

theorem of_finite [IsAlgClosed K] (f : X ⟶ pt K) [LocallyOfFiniteType f]
    [Finite ↥X] [IsReduced X] : FormallyUnramified f := by
  let Points (_ : ↥X) := pt K
  let h := (finiteReducedScheme_rationalPoints_isColimit f).some
  let e : (∐ Points) ≅ X := (colimit.isColimit (Discrete.functor Points)).coconePointUniqueUpToIso h
  apply cover
  intro x
  have he : Sigma.ι Points x ≫ e.hom = finiteReducedScheme_rationalPoint f x :=
    (colimit.isColimit (Discrete.functor Points)).comp_coconePointUniqueUpToIso_hom h ⟨x⟩
  refine ⟨_, Sigma.ι Points x ≫ e.hom, inferInstance, ?_, ?_⟩
  · rw [he]
    exact ⟨IsLocalRing.closedPoint K, finiteReducedScheme_rationalPoint_apply _ _ _⟩
  · rw [he, finiteReducedScheme_rationalPoint_ground]
    infer_instance

theorem chart {A : CommRingCat.{0}} (f : Spec A ⟶ pt K)
    [FormallyUnramified f] [LocallyOfFiniteType f] :
    DiscreteTopology (Spec A) ∧ IsReduced (Spec A) := by
  let a := Spec.preimage f
  let _ : Algebra K A := a.hom.toAlgebra
  have hu : a.hom.FormallyUnramified :=
    (HasRingHomProperty.Spec_iff (P := @FormallyUnramified)).mp
      (Spec.map_preimage f ▸ inferInstanceAs (FormallyUnramified f))
  have ht : a.hom.FiniteType :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp
      (Spec.map_preimage f ▸ inferInstanceAs (LocallyOfFiniteType f))
  let _ : Algebra.FormallyUnramified K A := hu
  let _ : Algebra.FiniteType K A := ht
  let _ : Module.Finite K A := Algebra.FormallyUnramified.finite_of_free K A
  let _ : IsArtinianRing A := IsArtinianRing.of_finite K A
  exact ⟨inferInstance, (affine_isReduced_iff _).mpr
    (Algebra.FormallyUnramified.isReduced_of_field K _)⟩

theorem to_finite (f : X ⟶ pt K) [FormallyUnramified f] [LocallyOfFiniteType f]
    [CompactSpace ↥X] : Finite ↥X ∧ IsReduced X := by
  have ha (j : X.affineCover.I₀) : DiscreteTopology (X.affineCover.X j) ∧
      IsReduced (X.affineCover.X j) := by
    let _ : FormallyUnramified (X.affineCover.f j ≫ f) :=
      MorphismProperty.comp_mem _ _ _ (IsZariskiLocalAtSource.of_isOpenImmersion _) ‹_›
    exact chart (X.affineCover.f j ≫ f)
  have : DiscreteTopology ↥X := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro x
    obtain ⟨j,y,rfl⟩ := X.affineCover.exists_eq x
    let _ : DiscreteTopology (X.affineCover.X j) := (ha j).1
    rw [← Set.image_singleton]
    exact (X.affineCover.f j).isOpenEmbedding.isOpenMap _ (isOpen_discrete _)
  refine ⟨finite_of_compact_of_discrete,?_⟩
  apply +allowSynthFailures @AlgebraicGeometry.IsReduced.of_openCover X X.affineCover
  exact fun i => (ha i).2

end Openness

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split
