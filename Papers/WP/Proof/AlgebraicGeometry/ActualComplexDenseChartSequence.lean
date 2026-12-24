import Papers.WP.Proof.AlgebraicGeometry.ActualComplexGenericFibreOpen
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDenseParameters
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexSmoothFramedChart

/-! Sequences avoiding a proper closed subset of a smooth complex chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale

open TopologicalSpace
local notation "ground" => Spec (CommRingCat.of ℂ)

variable {X : Scheme.{0}} {d : ℕ}

private theorem finite_fibres [IsAffine X] (q : X ⟶ Space d) [Etale q] :
    LocallyQuasiFinite q := by
  let A := MvPolynomial (Fin d) ℂ
  let B := Γ(X, ⊤)
  let _ : Algebra A B := (Spec.preimage (X.isoSpec.inv ≫ q)).hom.toAlgebra
  have he : X.isoSpec.inv ≫ q = Spec.algebraMap A B := (Spec.map_preimage _).symm
  have ht : Etale (Spec.algebraMap A B) := by
    rw [← he]
    infer_instance
  let _ : Algebra.Etale A B := RingHom.etale_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @Etale)).mp ht)
  have hq : LocallyQuasiFinite (Spec.algebraMap A B) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyQuasiFinite)).mpr
      (RingHom.quasiFinite_algebraMap.mpr inferInstance)
  rw [← he] at hq
  exact (MorphismProperty.cancel_left_of_respectsIso (P := @LocallyQuasiFinite)
    X.isoSpec.inv q).mp hq

theorem LocalChart.sequence [IsAffine X] {p : X ⟶ ground} (C : LocalChart p d)
    (U : X.Opens) (hU : Dense (U : Set X)) {x : Model d} (hx : x ∈ C.domain) :
    ∃ a : ℕ → Rational p, (∀ i, (a i).val (IsLocalRing.closedPoint ℂ) ∈ U) ∧
      PointLimit (fun i => (a i).val) atTop (C.point x) := by
  let _ := C.etale
  let _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian C.projection
  let _ : IsNoetherian X := ⟨⟩
  let _ := finite_fibres C.projection
  obtain ⟨V,ho,hv,he⟩ := open_under_dense C.projection U hU
  have hd := dense_parameters ho ⟨_,hv⟩
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp
    (hd.open_subset_closure_inter C.isOpen hx)
  refine ⟨fun i => ⟨C.point (u i),C.ground_eq (hu i).1⟩, ?_, ?_⟩
  · intro i
    apply he
    change (C.point (u i) ≫ C.projection) (IsLocalRing.closedPoint ℂ) ∈ V
    rw [C.section_eq (u i) (hu i).1]
    exact (hu i).2
  · intro r
    exact ((show RegularNear _ x from C.analytic x hx).self_of_nhds r).continuousAt.tendsto.comp ht

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
