import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfaceCompact
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfaceSeparated
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskFunction
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFibreMoving
import Papers.WP.Proof.AlgebraicGeometry.ActualIntegralCurveFiniteProjectiveLineMap
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalComponentSmoothPoint
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetCentreEquality
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneStablePencil

/-! The analytic surface of a smooth projective curve is connected in every genus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open WP.Geometry.Prestable

local notation "G₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (hr : 2 < 2 * g + n) (C : StableMarkedCurveFamily G₀ g n)

namespace Surface
variable [Smooth C.prestable.projection]

/-- A single smooth point whose complement is affine suffices for connectedness. -/
theorem affine_puncture :
    ∃ (a : Surface hr C) (U : C.prestable.curve.Opens), IsAffineOpen U ∧
      ∀ x : Surface hr C, x ≠ a → ⊤ ≤ x.point ⁻¹ᵁ U := by
  let X := C.prestable.curve
  let p := C.prestable.projection
  let _ := Moving.integral C
  let _ := Deligne.Split.stable_noetherian C
  have F := Deligne.Split.stable_fibre C
  let _ := F.proper
  let _ := F.finiteH1
  have hI : Set.range (𝟙 X : X ⟶ X) ∈ irreducibleComponents X := by
    rw [irreducibleComponents_eq_singleton, Set.mem_singleton_iff]
    exact Set.range_id
  obtain ⟨V, hV, j, t, hj, _, ht⟩ :=
    actualNodal_closedComponent_exists_principalRationalPoint p F.nodal (𝟙 X) hI
  rw [Category.id_comp] at hj
  have hd := actualNodal_closedComponent_dimension_eq_one p F.nodal (𝟙 X) hI
  have ha := actualIntegralCurve_cartierPoint_complement_isAffine p hd V hV j hj t ht
  let a : Surface hr C := ⟨j ≫ V.ι, (Category.assoc _ _ _).trans hj⟩
  refine ⟨a, _, ha, fun x hx z _ => ?_⟩
  change x.point z ∉ Set.range (j ≫ V.ι)
  rintro ⟨u, hu⟩
  have hxV : Set.range x.point ⊆ Set.range V.ι := by
    rintro _ ⟨w, rfl⟩
    exact ⟨j u, hu.trans (congrArg x.point (Subsingleton.elim z w))⟩
  let y := IsOpenImmersion.lift V.ι x.point hxV
  have he : y ≫ V.ι = x.point := IsOpenImmersion.lift_fac _ _ _
  let _ : IsAffine V := hV
  have hjy : j = y := by
    apply Disk.affine_eq (V.ι ≫ p) hj
    · rw [← Category.assoc, he]
      exact x.ground
    apply Subtype.ext
    let o := IsLocalRing.closedPoint ℂ
    change (j ≫ V.ι) o = (y ≫ V.ι) o
    rw [he, Subsingleton.elim o u, hu, Subsingleton.elim z u]
  exact hx (Surface.ext (he.symm.trans (congrArg (· ≫ V.ι) hjy.symm)))

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
