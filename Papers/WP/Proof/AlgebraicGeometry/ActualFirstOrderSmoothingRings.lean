import Papers.WP.Proof.AlgebraicGeometry.ActualFirstOrderSmoothingChart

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


variable [IsAlgClosed K] (e : A) [Algebra A B]
local notation "J" => Ideal.span (singleton e : Set A)
local notation "R" => A ⧸ J
local notation "j₀" => sp (Ideal.Quotient.mk (J))

set_option maxHeartbeats 740000 in
-- Move the affine étale lift to the chosen polynomial presentation of the curve.
theorem affine_node [Algebra R B] [IsScalarTower A R B]
    (ρ : A →+* K) (hρ : Function.Surjective ρ) (he : ρ e = 0)
    (u : k ≅ Spec (CommRingCat.of R)) (hu : u.hom ≫ j₀ = sp ρ)
    (q : X ⟶ Spec (CommRingCat.of R)) (z : k ⟶ X)
    (w : X ≅ Spec (CommRingCat.of B)) (hw : Spec.algebraMap R B = w.inv ≫ q)
    (b : B →+* K) (hb : sp b = z ≫ w.hom) (N : NodeNeighbourhood (q ≫ u.inv) (z o)) :
    Node e b := by
  obtain ⟨D',_,_,_,V,j,i,t,hj,hV,ht,hi,x,y,hxy,hf⟩ :=
    smoothing_chart _ z N e ρ hρ he
  let E' := Scheme.Γ.obj (Opposite.op V)
  let a := (Spec.preimage (V.isoSpec.inv ≫ j ≫ w.hom)).hom
  let r := (Spec.preimage (V.isoSpec.inv ≫ i)).hom
  let v := (Spec.preimage (t ≫ V.isoSpec.hom)).hom
  have ha : sp a = V.isoSpec.inv ≫ j ≫ w.hom := Spec.map_preimage _
  have hr : sp r = V.isoSpec.inv ≫ i := Spec.map_preimage _
  have hv : sp v = t ≫ V.isoSpec.hom := Spec.map_preimage _
  have hev : sp (v.comp r) = t ≫ i := by rw [sp_comp,hv,hr,Category.assoc,Iso.hom_inv_id_assoc]
  have hev' : v.comp a = b := by
    apply PencilSlice.sp_inj
    change sp (v.comp a) = sp b
    rw [sp_comp,hv,ha,hb,Category.assoc,Iso.hom_inv_id_assoc,← Category.assoc,ht]
  have ht' : sp (a.comp (algebraMap R B)) = V.isoSpec.inv ≫ j ≫ q := by
    rw [sp_comp,ha,show sp (algebraMap R B) = _ from hw]
    simp
  have H : IsPullback (sp r) (sp (a.comp (algebraMap R B))) (Spec.algebraMap A D') (j₀) := by
    have h₁ : IsPullback (𝟙 V) (j ≫ q) (j ≫ q ≫ u.inv) u.inv :=
      IsPullback.of_horiz_isIso (CommSq.mk (by simp))
    have h₂ := h₁.paste_horiz hi
    rw [Category.id_comp,← hu,Iso.inv_hom_id_assoc] at h₂
    rw [hr,ht']
    apply h₂.of_iso V.isoSpec (Iso.refl _) (Iso.refl _) (Iso.refl _)
    all_goals simp
  obtain ⟨hs,hk⟩ := quotient_properties _ _ _ _ H
  refine ⟨D',E',inferInstance,inferInstance,inferInstance,inferInstance,a,r,v,
    (HasRingHomProperty.Spec_iff (P := @Etale)).mp (by
      change Etale (sp a); rw [ha]; infer_instance),
    hs,?_,?_,fun z => DFunLike.congr_fun hev' z,x,y,(hf _ hev).1,(hf _ hev).2,hxy⟩
  · intro c
    have hh : r.comp (algebraMap A D') =
        (a.comp (algebraMap R B)).comp (Ideal.Quotient.mk (J)) := by
      apply PencilSlice.sp_inj
      rw [PencilSlice.sp_comp,PencilSlice.sp_comp]
      exact H.w
    rw [IsScalarTower.algebraMap_apply A R B]
    exact DFunLike.congr_fun hh c
  intro d
  refine (hk d).trans ?_
  rw [Ideal.map_span,Set.image_singleton,Ideal.mem_span_singleton]

end WP.AlgebraicGeometry.MarkedCurves.SocleLift.Smoothing
