import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFreshDisplacement

/-! The conormal of an arbitrary section over a local affine test. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Fibre

open Tail SepTree.Cutting

namespace Vertical

open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.SectionConormal.BaseChange WP.Geometry.IntrinsicConormalMatching.Coherence
open StableReal.OneMarked SepTree SepTree.AxisChart
local notation:max "aff " R:max => Spec (CommRingCat.of R)

open TensorProduct

variable {S T X Y U V B : Scheme.{0}}

theorem conormal_transport {σ : S ⟶ X} {τ : T ⟶ Y} {s : U ⟶ V} {t : T ⟶ B}
    {u : V ⟶ X} {a : U ⟶ S} {w : B ⟶ V} {r : T ⟶ U} {f : Y ⟶ X} {b : T ⟶ S}
    {j : B ⟶ Y} (hu : s ≫ u = a ≫ σ) (hw : t ≫ w = r ≫ s)
    (hf : τ ≫ f = b ≫ σ) (hj : t ≫ j = 𝟙 _ ≫ τ)
    (h : j ≫ f = w ≫ u) (e : r ≫ a = b)
    (hi : IsIso (conormalMap σ s u a hu))
    (hk : IsIso (conormalMap s t w r hw))
    (hl : IsIso (conormalMap τ t j (𝟙 _) hj)) :
    IsIso (conormalMap σ τ f b hf) := by
  have hm : IsIso (conormalMap σ t (w ≫ u) (r ≫ a) (compositeSquare σ s t u a hu w r hw)) := by
    have he : IsIso ((Scheme.Modules.pullback r).map (conormalMap σ s u a hu) ≫
        conormalMap s t w r hw) := inferInstance
    rw [conormal_comp] at he
    exact IsIso.of_isIso_comp_left ((Scheme.Modules.pullbackComp r a).hom.app (conormal σ)) _
  have hm' : IsIso (conormalMap σ t (j ≫ f) b (by rw [← Category.assoc,hj,
      Category.id_comp,hf])) := by
    rw [Derivative.align h]
    subst b
    exact hm
  rw [← conormal_post _ _ _ _ _ hf _ hj, ← Category.assoc] at hm'
  have he : IsIso (conormalMap σ τ f b hf ≫ (Scheme.Modules.pullbackId T).inv.app
      (conormal τ)) := IsIso.of_isIso_comp_right _ (conormalMap τ t j (𝟙 _) hj)
  exact IsIso.of_isIso_comp_right _ ((Scheme.Modules.pullbackId T).inv.app (conormal τ))

variable {R A D : Type} [CommRing R] [CommRing A] [CommRing D] [Algebra R A] [Algebra R D]

set_option maxHeartbeats 1150000 in
-- The tensor chart of the source is the pullback of the chosen affine open of the target.
theorem tensor_iso (p : X ⟶ S) (q : Y ⟶ aff D)
    (σ : S ⟶ X) (τ : aff D ⟶ Y) (f : Y ⟶ X) (b : aff D ⟶ S)
    [IsClosedImmersion σ] [IsClosedImmersion τ]
    (hs : σ ≫ p = 𝟙 _) (ht : τ ≫ q = 𝟙 _)
    (H : IsPullback f q p b) (hf : τ ≫ f = b ≫ σ)
    (a : aff R ⟶ S) [IsOpenImmersion a] (u : aff A ⟶ X) [IsOpenImmersion u]
    (ε : A →ₐ[R] R) (hu : u ≫ p = Spec.algebraMap R A ≫ a)
    (he : Spec.map (CommRingCat.ofHom ε.toRingHom) ≫ u = a ≫ σ)
    (hb : Spec.algebraMap R D ≫ a = b) :
    IsIso (conormalMap σ τ f b hf) := by
  let M := D ⊗[R] A
  let v := baseChangedAugmentation (T := D) ε
  let c := Spec.map (CommRingCat.ofHom ε.toRingHom)
  let t := Spec.map (CommRingCat.ofHom v.toRingHom)
  let w := Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : A →ₐ[R] M).toRingHom)
  let l := Spec.algebraMap D M
  let r := Spec.algebraMap R D
  have hw : t ≫ w = r ≫ c := affineSection_tensorSquare_comm (T := D) ε
  have hl : t ≫ l = 𝟙 _ := by
    change Spec.map (CommRingCat.ofHom v.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap D M)) = _
    rw [← Spec.map_comp,← Spec.map_id]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext v.commutes)
  have hc : c ≫ Spec.algebraMap R A = 𝟙 _ := by
    change Spec.map (CommRingCat.ofHom ε.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R A)) = _
    rw [← Spec.map_comp,← Spec.map_id]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext ε.commutes)
  have hC : IsPullback w l (u ≫ p) b := by
    rw [hu,← hb]
    have h : IsPullback w l (Spec.algebraMap R A) r :=
      (isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct R D A)).flip
    exact isPullback_comp_mono h a
  let j := H.lift (w ≫ u) l (by rw [Category.assoc]; exact hC.w)
  have hj : j ≫ f = w ≫ u := H.lift_fst _ _ _
  have hj' : j ≫ q = l := H.lift_snd _ _ _
  have hjO : IsOpenImmersion j :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      (IsPullback.of_bot (hj'.symm ▸ hC) hj.symm H) inferInstance
  have hen : t ≫ j = 𝟙 _ ≫ τ := by
    rw [Category.id_comp]
    apply H.hom_ext
    · rw [Category.assoc,hj,← Category.assoc,hw,Category.assoc,he,← Category.assoc,
        show r ≫ a = _ from hb,hf]
    rw [Category.assoc,hj',hl,ht]
  let _ : IsClosedImmersion c :=
    IsClosedImmersion.spec_of_surjective _ (fun z => ⟨algebraMap R A z, ε.commutes z⟩)
  let _ : IsClosedImmersion t :=
    IsClosedImmersion.spec_of_surjective _ (fun z => ⟨algebraMap D M z, v.commutes z⟩)
  have h₀ := sectionChart_isPullback p σ hs (Spec.algebraMap R A) c hc a u hu he
  have h₁ := sectionChart_isPullback q τ ht l t hl (𝟙 _) j
    (hj'.trans (Category.comp_id _).symm) hen
  exact conormal_transport he hw hf hen hj hb
    (openConormalMap_isIso _ _ _ _ _ h₀) (affineSection_tensorConormalMap_isIso ε)
    (openConormalMap_isIso _ _ _ _ _ h₁)

end Vertical

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
