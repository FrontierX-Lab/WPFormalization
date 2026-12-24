import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalModuleFrameScalarChange
import Papers.WP.Proof.AlgebraicGeometry.ActualTwoOpenNativeObstruction
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! A closed point of an original affine ground chart is evaluated by its
own maximal ideal and its own rational point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open WP.AlgebraicGeometry.CurveGenus
open WP.AlgebraicGeometry.MarkedCurves.ActualRelativeCanonicalModuleFrame

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}}

/-- On the actual affine section ring, each original closed point is
represented by its field evaluation with exactly its original maximal ideal. -/
theorem exists_actualAffineClosedPointEvaluation
    (q : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType q]
    (V : X.Opens) (hV : IsAffineOpen V) (x : V.toScheme)
    (hx : IsClosed ({V.ι x} : Set X)) :
    letI := actualOpenGroundAlgebra q V
    ∃ ε : Γ(X, V) →ₐ[K] K,
      RingHom.ker ε.toRingHom = (hV.isoSpec.hom x).asIdeal := by
  let : Algebra K Γ(X, V) := actualOpenGroundAlgebra q V
  let z := hV.isoSpec.hom x
  let c : CommRingCat.of K ⟶ Γ(X, V) := CommRingCat.ofHom (algebraMap K Γ(X, V))
  have hConst : c = affineGroundConstants q V := by
    change (WP.Geometry.GroundSections.constants q ≫
      X.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op) = _
    exact Category.assoc _ _ _
  have hGround : Spec.map c = hV.fromSpec ≫ q := by
    rw [hConst, ← specPreimage_affineGroundConstants hV, Spec.map_preimage]
  let p := Spec.map c
  let : LocallyOfFiniteType p := by
    change LocallyOfFiniteType (Spec.map c)
    rw [hGround]
    infer_instance
  have hz : hV.fromSpec z = V.ι x :=
    congrArg (fun f : V.toScheme ⟶ X => f x) hV.isoSpec_hom_fromSpec
  have hzClosed : IsClosed ({z} : Set (Spec Γ(X, V))) := by
    have hSet : {z} = hV.fromSpec ⁻¹' ({V.ι x} : Set X) := by
      ext w
      change w = z ↔ hV.fromSpec w = V.ι x
      rw [← hz]
      exact hV.fromSpec.isOpenEmbedding.injective.eq_iff.symm
    rw [hSet]
    exact hx.preimage hV.fromSpec.continuous
  let j := pointOfClosedPoint p z hzClosed
  let e := Spec.preimage j
  have he : c ≫ e = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, Spec.map_id]
    exact pointOfClosedPoint_comp p z hzClosed
  let ε : Γ(X, V) →ₐ[K] K :=
    { __ := e.hom
      commutes' := fun k => ConcreteCategory.congr_hom he k }
  refine ⟨ε, ?_⟩
  have hj : Spec.map e (IsLocalRing.closedPoint K) = z := by
    rw [Spec.map_preimage]
    exact pointOfClosedPoint_apply p z hzClosed _
  have hIdeal := congrArg PrimeSpectrum.asIdeal hj
  change (IsLocalRing.maximalIdeal K).comap e.hom = z.asIdeal at hIdeal
  rw [IsLocalRing.maximalIdeal_eq_bot] at hIdeal
  exact hIdeal

end WP.AlgebraicGeometry.MarkedCurves
