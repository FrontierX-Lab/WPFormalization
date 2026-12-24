import Papers.WP.Proof.AlgebraicGeometry.ActualGeometricDomainByEvaluation
import Mathlib.AlgebraicGeometry.Properties


/-! Irreducibility after scalar extension from an algebraically closed field. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped TensorProduct
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal

variable {K L D : Type} [Field K] [IsAlgClosed K] [Field L]
  [CommRing D] [Algebra K D] [IsDomain D] [Algebra.FiniteType K D]

variable {X : Scheme.{0}} [IsIntegral X] (q : X ⟶ Spec (CommRingCat.of K))
    [LocallyOfFiniteType q]

/-- Inverse images of nonempty affine opens after scalar extension are irreducible. -/
theorem affine_preimage_irreducible (y : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K))
    (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U] :
    IsPreirreducible ((pullback.fst q y) ⁻¹' (U : Set X)) := by
  let A := Γ(X,U)
  let p := hU.fromSpec
  let : Algebra K A := (Spec.preimage (p ≫ q)).hom.toAlgebra
  let : Algebra K L := (Spec.preimage y).hom.toAlgebra
  have hp : Spec.algebraMap K A = p ≫ q := Spec.map_preimage _
  have hy : Spec.algebraMap K L = y := Spec.map_preimage _
  let : IsDomain A := inferInstanceAs (IsDomain Γ(X,U))
  have h₁ : LocallyOfFiniteType (p ≫ q) := inferInstanceAs (LocallyOfFiniteType (hU.fromSpec ≫ q))
  have h₂ : LocallyOfFiniteType (Spec.algebraMap K A) := hp.symm ▸ h₁
  let : Algebra.FiniteType K A := RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp h₂)
  let : IsDomain (A ⊗[K] L) := tensor_domain K A L
  let f := pullback.fst q y
  let j := pullback.fst f p
  have hc : IsPullback (pullback.snd f p) (j ≫ pullback.snd q y)
      (Spec.algebraMap K A) (Spec.algebraMap K L) := by
    rw [hp,hy]
    exact (IsPullback.of_hasPullback f p).flip.paste_vert (IsPullback.of_hasPullback q y)
  let e := hc.isoPullback ≪≫ pullbackSpecIso K A L
  let : IrreducibleSpace ↥(pullback f p) :=
    Function.Surjective.irreducibleSpace e.inv.continuous e.inv.homeomorph.surjective
  have he := PreirreducibleSpace.isPreirreducible_univ.image _
    (pullback.fst f p).continuous.continuousOn
  rw [Set.image_univ, Scheme.Pullback.range_fst] at he
  rwa [← hU.range_fromSpec]

/-- Over an algebraically closed field every integral finite-type scheme
is geometrically irreducible. -/
theorem irreducible_base_change (y : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K)) :
    IrreducibleSpace ↥(pullback q y) := by
  let f := pullback.fst q y
  let : Surjective y := ⟨fun _ => ⟨IsLocalRing.closedPoint L,Subsingleton.elim _ _⟩⟩
  have hs := f.surjective
  have : Nonempty ↥(pullback q y) := hs.nonempty
  refine @IrreducibleSpace.mk _ _ ⟨?_⟩ inferInstance
  intro P Q hP hQ h₁ h₂
  obtain ⟨x,_,hx⟩ := h₁
  obtain ⟨y',_,hy⟩ := h₂
  obtain ⟨U,hU,hu,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (f x))
  obtain ⟨W,hW,hw,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (f y'))
  let : Nonempty U := ⟨⟨f x,hu⟩⟩
  let : Nonempty W := ⟨⟨f y',hw⟩⟩
  obtain ⟨z,_,hz,hz'⟩ := PreirreducibleSpace.isPreirreducible_univ U W U.isOpen W.isOpen
    ⟨f x,trivial,hu⟩ ⟨f y',trivial,hw⟩
  obtain ⟨t,rfl⟩ := hs z
  obtain ⟨a,_,ha,ha'⟩ := affine_preimage_irreducible q y U hU P (f ⁻¹' (W : Set X))
    hP (W.isOpen.preimage f.continuous) ⟨x,hu,hx⟩ ⟨t,hz,hz'⟩
  obtain ⟨b,_,hb⟩ := affine_preimage_irreducible q y W hW P Q hP hQ ⟨a,ha',ha⟩ ⟨y',hw,hy⟩
  exact ⟨b,trivial,hb⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal
