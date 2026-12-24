import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinNodeSmooth

/-! Restrict an étale neighborhood over a Zariski chart, retaining the same marked point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open scoped Topology

open WP.Geometry.Prestable WP.Geometry.NodeAlgebra
open WP.AlgebraicGeometry.UniversalSmoothing WP.AlgebraicGeometry.UniversalSmoothing.NodeTensor
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Sheet

open Smoothing Forget.Fibre.Jet Polynomial PencilSlice


attribute [local instance] PointedPrestableFamily.proper PointedPrestableFamily.lfp
  PointedPrestableFamily.flat ActualRelativeStandardNodeChart.coeffRing
  ActualRelativeStandardNodeChart.vEtale ActualRelativeStandardNodeChart.nEtale

local notation "o" => IsLocalRing.closedPoint ℂ

variable {S Z W : Scheme.{0}} {g n : ℕ} (F : StableMarkedCurveFamily S g n)
local notation "p" => F.prestable.projection

theorem restrict_etale {X : Scheme.{0}} (r : W ⟶ X) [IsOpenImmersion r] (x : Point W)
    (j : Z ⟶ X) [Etale j] (m : Point Z) (he : m ≫ j = x ≫ r) :
    ∃ (B : CommRingCat.{0}) (t : Point (Spec B)) (k : Spec B ⟶ Z) (q : Spec B ⟶ W),
      Etale k ∧ Etale q ∧ t ≫ k = m ∧ t ≫ q = x ∧ k ≫ j = q ≫ r := by
  let v := pullback.lift m x he
  obtain ⟨B,i,hi,b,hb⟩ := Scheme.exists_Spec_apply_eq (v o)
  obtain ⟨t,ht,_⟩ := actualEtale_lift_algebraicallyClosedPoint i v b hb
  refine ⟨B,t,i ≫ pullback.fst j r,i ≫ pullback.snd j r,inferInstance,
    inferInstance,?_,?_,?_⟩
  · rw [← Category.assoc,ht]
    exact pullback.lift_fst _ _ _
  · rw [← Category.assoc,ht]
    exact pullback.lift_snd _ _ _
  rw [Category.assoc,Category.assoc,pullback.condition]

theorem node_singular [IsAffine S] {j : Z ⟶ F.prestable.curve} [Etale j]
    (C : ActualRelativeStandardNodeChart (p) j) (m : Point Z)
    (hx : pull (m ≫ C.n) (first C.smoothing) = 0)
    (hy : pull (m ≫ C.n) (second C.smoothing) = 0) :
    j (m o) ∉ (p).smoothLocus := by
  intro h
  let r := (p).smoothLocus.ι
  have hsub : Set.range (m ≫ j) ⊆ Set.range r := by
    rintro _ ⟨z,rfl⟩
    rw [Subsingleton.elim z (IsLocalRing.closedPoint ℂ)]
    exact ⟨⟨_,h⟩,rfl⟩
  let x := IsOpenImmersion.lift r (m ≫ j) hsub
  have hr : Smooth (r ≫ p) := by
    apply Scheme.Hom.smoothLocus_eq_top_iff.mp
    rw [← Scheme.Hom.preimage_smoothLocus_eq]
    ext z
    exact ⟨fun _ => trivial, fun _ => z.property⟩
  obtain ⟨B,t,k,q,hk,hq,ht,_,he⟩ :=
    restrict_etale r x j m (IsOpenImmersion.lift_fac _ _ _).symm
  apply affine_node_test C.smoothing C.v (k ≫ C.n) _ t
  · rwa [← Category.assoc,ht]
  · rwa [← Category.assoc,ht]
  rw [Category.assoc,← C.projection_eq,← Category.assoc,he,Category.assoc]
  infer_instance

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Sheet
