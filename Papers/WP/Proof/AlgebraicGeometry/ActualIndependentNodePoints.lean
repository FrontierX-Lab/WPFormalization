import Papers.WP.Proof.AlgebraicGeometry.ActualIndependentNodeFinite
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteReducedSchemeRationalPoints

/-! Rational nodes over a parameter, detected by the actual singular scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.Geometry.NodeAlgebra
open WP.AlgebraicGeometry.UniversalSmoothing WP.AlgebraicGeometry.UniversalSmoothing.NodeTensor
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Smoothing

open Forget.Fibre.Jet Polynomial PencilSlice
local notation "k" => Spec (CommRingCat.of ℂ)

open SmoothingDensity Filter
open scoped _root_.Topology
local notation "o" => IsLocalRing.closedPoint ℂ
variable {S : Scheme.{0}} {g n : ℕ} (F : StableMarkedCurveFamily S g n)
local notation "p" => F.prestable.projection

attribute [local instance] PointedPrestableFamily.proper PointedPrestableFamily.lfp
  PointedPrestableFamily.flat finite_bad

def Nodes (s : Point S) := {u : Point (bad F) // u ≫ projection F = s}

theorem finite_fibre (s : Point S) : Finite ↥(pullback (projection F) s) := by
  let q := pullback.snd (projection F) s
  let _ : IsFinite q := MorphismProperty.pullback_snd _ _ (finite_bad F)
  have h := q.finite_preimage_singleton o
  exact Set.finite_univ_iff.mp (h.subset fun _ _ => Subsingleton.elim _ _)

theorem finite_nodes (s : Point S) : Finite (Nodes F s) := by
  let _ := finite_fibre F s
  let q := pullback.snd (projection F) s
  let e : Nodes F s → {u : Point (pullback (projection F) s) // u ≫ q = 𝟙 _} :=
    fun u => ⟨pullback.lift u.val (𝟙 _) (u.property.trans (Category.id_comp _).symm),
      pullback.lift_snd _ _ _⟩
  have hi : Function.Injective e := by
    intro a b hab
    apply Subtype.ext
    have eq := congrArg (fun u => Subtype.val u ≫ pullback.fst (projection F) s) hab
    simpa only [e,pullback.lift_fst] using eq
  exact Finite.of_injective _ ((pointEquivClosedPoint q).injective.comp hi)

theorem node_of_singular (s : Point S) (h : ¬ Smooth (pullback.snd p s)) :
    Nonempty (Nodes F s) := by
  have he : s o ∈ Set.range (projection F) := by
    by_contra hn
    have h₀ : s o ∈ good F := by
      change s o ∈ (good F : Set S)
      rwa [good_eq]
    let a := pullback.fst p s
    let b := pullback.snd p s
    have hi : Set.range a ⊆ Set.range (p).smoothLocus.ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨x,rfl⟩
      apply (mem_actualProperFibreContainedOpen p (p).smoothLocus _).mp h₀ _
      change (a ≫ p) x = _
      rw [pullback.condition,Scheme.Hom.comp_apply,Subsingleton.elim (b x) o]
    let j := IsOpenImmersion.lift (p).smoothLocus.ι a hi
    let u := (p).smoothLocus.ι
    have hj : j ≫ u = a := IsOpenImmersion.lift_fac _ _ _
    have H : IsPullback j b (u ≫ p) s := by
      refine IsPullback.mk' (by rw [← Category.assoc,hj]; exact pullback.condition) ?_ ?_
      · intro T l r h₁ h₂
        apply pullback.hom_ext _ h₂
        change l ≫ a = r ≫ a
        rw [← hj,← Category.assoc,← Category.assoc,h₁]
      · intro T l r h'
        let c : (l ≫ u) ≫ p = r ≫ s := by rw [Category.assoc,h']
        refine ⟨pullback.lift _ _ c,(cancel_mono u).mp ?_,pullback.lift_snd _ _ c⟩
        rw [Category.assoc,hj]
        exact pullback.lift_fst _ _ c
    exact h (MorphismProperty.of_isPullback (P := @Smooth) H
      (smoothLocus_openRestriction_smooth p))
  obtain ⟨n₀,hn⟩ := he
  obtain ⟨z,_,_⟩ := Scheme.exists_preimage_of_isPullback
    (IsPullback.of_hasPullback (projection F) s) n₀ o hn
  let _ := finite_fibre F s
  let a := finiteReducedScheme_rationalPoint (pullback.snd (projection F) s) z
  refine ⟨a ≫ pullback.fst (projection F) s,?_⟩
  rw [Category.assoc,pullback.condition,← Category.assoc,
    finiteReducedScheme_rationalPoint_ground,Category.id_comp]


end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Smoothing
