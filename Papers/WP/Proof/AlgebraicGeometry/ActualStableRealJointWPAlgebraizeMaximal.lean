import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPAlgebraizePole
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineTargetSectionMap
import Papers.WP.Proof.AlgebraicGeometry.ActualBranchGenericDedekind

/-! Closed points of the original affine open detect every possible pole. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Comparison

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre

local notation "k₀" => Spec (CommRingCat.of ℂ)
local notation "o" => IsLocalRing.closedPoint ℂ
variable {g n : ℕ} {hr : 2 < 2 * g + n}
    {C : StableMarkedCurveFamily k₀ g n} [Smooth C.prestable.projection]

local notation "X" => C.prestable.curve
local notation "q" => C.prestable.projection
local notation "M" => Surface hr C
local notation "ev" => actualMarkedOpenEvaluation

variable {U : C.prestable.curve.Opens} (hU : IsAffineOpen U)
set_option quotPrecheck false
local notation "R" => Γ(C.prestable.curve,U)

include hU in
theorem section_dedekind [Nonempty U] : IsDedekindDomain (R) := by
  let _ := Moving.integral C
  have _ : Smooth (𝟙 _ ≫ (q)) := by rw [Category.id_comp]; infer_instance
  have hd := RationalGluing.smooth_open_dimension C (𝟙 _)
  rw [Category.id_comp] at hd
  exact IntegralCover.open_curve_dedekind (q) (smoothAt_of_smooth _)
    (Deligne.Split.stable_fibre C).dimension.le hU.fromSpec

include hU in
omit [Smooth C.prestable.projection] in
theorem realize_maximal (hr : 2 < 2 * g + n) (m : Ideal (R)) [m.IsMaximal] :
    ∃ x : Surface hr C, site x ∈ U ∧ ∀ s : R, readSection s x = 0 ↔ s ∈ m := by
  let _ := C.prestable.lfp
  let _ := (Spec.preimage (hU.fromSpec ≫ (q))).hom.toAlgebra
  have he : Spec.algebraMap ℂ (R) = hU.fromSpec ≫ (q) := Spec.map_preimage _
  have : LocallyOfFiniteType (Spec.algebraMap ℂ (R)) := by rw [he]; infer_instance
  have : Algebra.FiniteType ℂ (R) :=
    RingHom.finiteType_algebraMap.mp ((HasRingHomProperty.Spec_iff
      (P := @LocallyOfFiniteType)).mp (show LocallyOfFiniteType (Spec.algebraMap ℂ (R))
        from inferInstance))
  let _ := Ideal.Quotient.field m
  have : Module.Finite ℂ ((R) ⧸ m) := finite_of_finite_type_of_isJacobsonRing ℂ _
  let f : ((R) ⧸ m) →ₐ[ℂ] ℂ := IsAlgClosed.lift
  let v := f.comp (Ideal.Quotient.mkₐ ℂ m)
  let t := CommRingCat.ofHom v.toRingHom
  have ht : Spec.map t ≫ hU.fromSpec ≫ (q) = 𝟙 _ := by
    rw [← he,Spec.algebraMap,← Spec.map_comp,← Spec.map_id]
    congr 1
    ext a
    exact v.commutes a
  let x : Surface hr C := ⟨Spec.map t ≫ hU.fromSpec,by rw [Category.assoc,ht]⟩
  have hx : site x ∈ U := by
    change site x ∈ (U : Set (X))
    rw [← hU.range_fromSpec]
    exact ⟨Spec.map t (o),rfl⟩
  have hu := in_open.mp hx
  have hmap := affineTargetSectionMap_eq_preimage x.point (eq_top_iff.mpr hu) hU
    (Spec.map t) rfl
  rw [Spec.preimage_map] at hmap
  refine ⟨x,hx,fun s => ?_⟩
  rw [readSection,dite_eq_left hu,show ev x.point U hu s = v s from
    ConcreteCategory.congr_hom hmap s]
  change f (Ideal.Quotient.mk m s) = 0 ↔ s ∈ m
  rw [map_eq_zero_iff f f.injective]
  exact Ideal.Quotient.eq_zero_iff_mem

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Comparison
