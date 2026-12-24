import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedDiagonalLocalRepresentatives
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified

/-! Infinitesimal uniqueness for the original marked arrows on arbitrary test schemes. -/

noncomputable section
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Opposite

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} {g n : ℕ} (F G : StableMarkedCurveFamily S g n)

private abbrev markedIsoPresheaf := (actualStableMarkedIsomorphismZariskiSheaf F G).obj

/-- Any formally unramified representative of the original marked arrows
gives uniqueness across a nilpotent closed thickening of the actual test. -/
theorem actualStableMarkedIsomorphism_restriction_injective_of_formallyUnramified
    (Y : Over S) [FormallyUnramified Y.hom] (E : (markedIsoPresheaf F G).RepresentableBy Y)
    {T₀ T : Scheme.{0}} (i : T₀ ⟶ T) [IsClosedImmersion i] (hi : IsNilpotent i.ker)
    (b : T ⟶ S) :
    Function.Injective ((markedIsoPresheaf F G).map
      (Over.homMk i : Over.mk (i ≫ b) ⟶ Over.mk b).op) := by
  intro a d h
  let j : Over.mk (i ≫ b) ⟶ Over.mk b := Over.homMk i
  let f : Over.mk b ⟶ Y := E.homEquiv.symm a
  let k : Over.mk b ⟶ Y := E.homEquiv.symm d
  have hj : j ≫ f = j ≫ k := by
    apply E.homEquiv.injective
    rw [E.homEquiv_comp, E.homEquiv_comp]
    simpa only [f, k, Equiv.apply_symm_apply] using h
  have hLeft : i ≫ f.left = i ≫ k.left :=
    congrArg (fun v : Over.mk (i ≫ b) ⟶ Y ↦ v.left) hj
  have hBase : f.left ≫ Y.hom = k.left ≫ Y.hom := (Over.w f).trans (Over.w k).symm
  have he : f = k := Over.OverMorphism.ext (FormallyUnramified.hom_ext i hi Y.hom hLeft hBase)
  exact E.homEquiv.symm.injective he

/-- The same restriction preserves the entire original ordered family arrow,
including its projection and all marks on the Cartesian curves. -/
theorem actualStableMarkedCartesianRestriction_injective_of_formallyUnramified
    (Y : Over S) [FormallyUnramified Y.hom] (E : (markedIsoPresheaf F G).RepresentableBy Y)
    {T₀ T : Scheme.{0}} (i : T₀ ⟶ T) [IsClosedImmersion i] (hi : IsNilpotent i.ker)
    (b : T ⟶ S) :
    Function.Injective (fun a : cartesianStableFamily F b ⟶ cartesianStableFamily G b ↦
      (cartesianStableFamilyFunctor i).map a) := by
  intro a d h
  apply actualStableMarkedIsomorphism_restriction_injective_of_formallyUnramified F G Y E i hi b
  rw [actualStableMarkedIsomorphismZariskiSheaf_map_comp,
    actualStableMarkedIsomorphismZariskiSheaf_map_comp]
  let e := cartesianStableFamilyComposition (g := g) (n := n) b i
  exact congrArg (fun f : (cartesianStableFamilyFunctor i).obj (cartesianStableFamily F b) ⟶
      (cartesianStableFamilyFunctor i).obj (cartesianStableFamily G b) ↦
    e.inv.app F ≫ f ≫ e.hom.app G) h

/-- The genuine finite-type coordinate representatives give infinitesimal
uniqueness over any test scheme, including tests with nilpotents. -/
theorem actualStableMarkedCartesianRestriction_injective_of_affineCoordinates
    (p : S ⟶ Spec (CommRingCat.of ℂ)) (U : S.AffineOpenCover.{0})
    (D : ∀ a, ActualStableMarkedDiagonalCoordinates
      (cartesianStableFamily F (U.f a)) (cartesianStableFamily G (U.f a)))
    {T₀ T : Scheme.{0}} (i : T₀ ⟶ T) [IsClosedImmersion i] (hi : IsNilpotent i.ker)
    (b : T ⟶ S) :
    Function.Injective (fun a : cartesianStableFamily F b ⟶ cartesianStableFamily G b ↦
      (cartesianStableFamilyFunctor i).map a) := by
  obtain ⟨Y, ⟨E⟩, _, _, hUnram, _⟩ :=
    exists_actualStableMarkedIsomorphism_of_affineCoordinates F G p U D
  exact actualStableMarkedCartesianRestriction_injective_of_formallyUnramified F G Y E i hi b

/-- At the relative identity, an original marked automorphism reducing to the
identity on a nilpotent closed thickening must itself be the identity. -/
theorem actualStableMarkedAutomorphism_eq_identity_of_affineCoordinates
    (p : S ⟶ Spec (CommRingCat.of ℂ)) (U : S.AffineOpenCover.{0})
    (D : ∀ a, ActualStableMarkedDiagonalCoordinates
      (cartesianStableFamily F (U.f a)) (cartesianStableFamily F (U.f a)))
    {T₀ T : Scheme.{0}} (i : T₀ ⟶ T) [IsClosedImmersion i] (hi : IsNilpotent i.ker)
    (b : T ⟶ S) (a : cartesianStableFamily F b ⟶ cartesianStableFamily F b)
    (ha : (cartesianStableFamilyFunctor i).map a = 𝟙 _) : a = 𝟙 _ :=
  (actualStableMarkedCartesianRestriction_injective_of_affineCoordinates F F p U D i hi b)
    (ha.trans ((cartesianStableFamilyFunctor i).map_id (cartesianStableFamily F b)).symm)

end WP.AlgebraicGeometry.MarkedCurves
