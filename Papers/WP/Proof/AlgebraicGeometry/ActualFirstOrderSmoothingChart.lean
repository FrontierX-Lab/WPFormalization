import Papers.WP.Proof.AlgebraicGeometry.ActualFirstOrderSmoothingOrigins

/-! First-order smoothing with a prescribed singular point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry WP.Geometry.Prestable WP.AlgebraicGeometry.UniversalSmoothing
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.SocleLift.Smoothing

open PencilSlice.AffineLift NodeTensor

variable {A B E D K : Type} [CommRing A] [CommRing B] [CommRing D] [CommRing E] [Field K]
    {X Y Z : Scheme.{0}}
local notation "k" => Spec (CommRingCat.of K)
local notation "o" => IsLocalRing.closedPoint K


open NodeSectionExpansion

theorem sp_comp (f : A →+* B) (g : B →+* E) : sp (g.comp f) = sp g ≫ sp f :=
  PencilSlice.sp_comp _ _

set_option maxHeartbeats 820000 in
-- Retain the chosen origin through both affine coefficient-change squares.
theorem smoothing_chart [IsAlgClosed K] (q : X ⟶ k) (z : k ⟶ X)
    (N : NodeNeighbourhood q (z o)) (e : A) (ρ : A →+* K)
    (hρ : Function.Surjective ρ) (he : ρ e = 0) :
    ∃ (D : Type) (_ : CommRing D) (_ : Algebra A D) (_ : Module.Flat A D)
      (V : Scheme.{0}) (j : V ⟶ X) (i : V ⟶ Spec (CommRingCat.of D)) (t : k ⟶ V),
      Etale j ∧ IsAffine V ∧ t ≫ j = z ∧
      IsPullback i (j ≫ q) (Spec.algebraMap A D) (sp ρ) ∧
      ∃ x y : D, x * y = algebraMap A D e ∧
        ∀ f : D →+* K, sp f = t ≫ i → f x = 0 ∧ f y = 0 := by
  let a := sp (special (K := K)).toRingHom
  let : IsIso a := inferInstanceAs (IsIso
    (Scheme.Spec.mapIso (special (K := K)).toRingEquiv.toCommRingCatIso.op).hom)
  let := N.nodeEtale
  let := N.curveEtale
  let l := coefficientChangeAt ρ e 0 he
  let : IsClosedImmersion (sp ρ) := IsClosedImmersion.spec_of_surjective _ hρ
  have H : IsPullback (sp l) (relativeAffineNodeProjection (0 : K))
      (relativeAffineNodeProjection e) (sp ρ) := coefficientChangeAt_isPullback ρ e 0 he
  let : IsClosedImmersion (sp l) := MorphismProperty.of_isPullback H.flip inferInstance
  let _ := l.toAlgebra
  obtain ⟨V,h,Q,i,_,⟨w,hw⟩,ht,hi⟩ :=
    etaleSchemeChartLiftAtPoint (R := CoordinateRing A e) (N.toNode ≫ a) (onto l) N.point
  let : IsClosedImmersion i := MorphismProperty.of_isPullback hi.flip inferInstance
  let j := h ≫ N.toCurve
  obtain ⟨t,ht',ht''⟩ := actualEtale_lift_algebraicallyClosedPoint j z w
    (by rw [show j = _ from rfl,Scheme.Hom.comp_apply,hw,N.curve_point])
  let b := algebraMap (CoordinateRing A e) Q.Ring
  let _ := Algebra.compHom Q.Ring (algebraMap A (CoordinateRing A e))
  have hb : Spec.algebraMap A Q.Ring = sp b ≫ relativeAffineNodeProjection e := by
    exact PencilSlice.sp_comp _ _
  have hf : Flat (Spec.algebraMap A Q.Ring) := by
    let := node_flat e
    rw [hb]
    infer_instance
  let _ : Module.Flat A Q.Ring := RingHom.flat_algebraMap_iff.mp
    ((HasRingHomProperty.Spec_iff (P := @Flat)).mp hf)
  refine ⟨Q.Ring, inferInstance, inferInstance, inferInstance, V, j, i, t, inferInstance,
    isAffine_of_isAffineHom i, ht', ?_, (b (left e)), (b (right e)), ?_, ?_⟩
  · have eq : j ≫ q = (h ≫ N.toNode ≫ a) ≫ relativeAffineNodeProjection (0 : K) := by
      rw [Category.assoc, Category.assoc, Category.assoc,
        show a ≫ relativeAffineNodeProjection (0 : K) = _ from original_ground,
        ← N.ground_square]
    rw [hb,eq]
    exact hi.paste_vert H
  · rw [← map_mul,show left e * right e = _ from coordinate_relation A e]
    rfl
  intro f hφ
  refine vanishes ρ he (t ≫ h ≫ N.toNode ≫ a) ?_ (f.comp b) ?_
  · rw [Scheme.Hom.comp_apply,ht'',Scheme.Hom.comp_apply,hw,
      Scheme.Hom.comp_apply,N.origin_point]
  rw [sp_comp, hφ, Category.assoc, show i ≫ sp b = (h ≫ N.toNode ≫ a) ≫ sp l from hi.w,
    Category.assoc, Category.assoc t, Category.assoc h, Category.assoc N.toNode]

end WP.AlgebraicGeometry.MarkedCurves.SocleLift.Smoothing
