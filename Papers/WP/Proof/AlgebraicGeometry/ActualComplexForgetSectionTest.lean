import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetSectionLocal

/-! Pullback of any conormal comparison to local affine tests. -/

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

variable {S T X Y : Scheme.{0}} {D : Type} [CommRing D] [IsLocalRing D]

theorem section_test [IsAffine S] [IsAffine T] (p : X ⟶ S) (q : Y ⟶ T)
    (σ : S ⟶ X) (τ : T ⟶ Y) (f : Y ⟶ X) (b : T ⟶ S) [IsSeparated p] [IsSeparated q]
    (hs : σ ≫ p = 𝟙 _) (ht : τ ≫ q = 𝟙 _)
    (H : IsPullback f q p b) (hf : τ ≫ f = b ≫ σ) (x : aff D ⟶ T) :
    IsIso ((Scheme.Modules.pullback x).map (conormalMap σ τ f b hf)) := by
  let z := pullback.lift (x ≫ τ) (𝟙 (aff D)) (by rw [Category.assoc,ht,Category.comp_id,
    Category.id_comp])
  let u := pullback.fst q x
  let v := pullback.snd q x
  have hu : z ≫ u = x ≫ τ := pullback.lift_fst _ _ _
  have hv : z ≫ v = 𝟙 _ := pullback.lift_snd _ _ _
  let _ : IsClosedImmersion (σ ≫ p) := by rw [hs]; infer_instance
  let _ : IsClosedImmersion σ := IsClosedImmersion.of_comp _ p
  let _ : IsClosedImmersion (τ ≫ q) := by rw [ht]; infer_instance
  let _ : IsClosedImmersion τ := IsClosedImmersion.of_comp _ q
  let _ : IsClosedImmersion (z ≫ v) := by rw [hv]; infer_instance
  let _ : IsClosedImmersion z := IsClosedImmersion.of_comp _ v
  have he : IsPullback u v q x := IsPullback.of_hasPullback _ _
  have hi := local_iso q v τ z u x ht hv he hu
  have hj := local_iso p v σ z (u ≫ f) (x ≫ b) hs hv (he.paste_horiz H)
    (compositeSquare _ _ _ _ _ hf _ _ hu)
  have hk : IsIso ((Scheme.Modules.pullback x).map (conormalMap σ τ f b hf) ≫
      conormalMap τ z u x hu) := by
    rw [conormal_comp]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (conormalMap τ z u x hu)

variable {A B C U W : Scheme.{0}}

theorem post_test (σ : A ⟶ B) (τ : S ⟶ C) (η : S ⟶ U)
    (c : C ⟶ B) (b : S ⟶ A) (hc : τ ≫ c = b ≫ σ)
    (a : U ⟶ C) (ha : η ≫ a = 𝟙 _ ≫ τ)
    (x : T ⟶ S) (h : IsIso ((Scheme.Modules.pullback x).map (conormalMap σ τ c b hc))) :
    (Scheme.Modules.pullback x).map (conormalMap σ η (a ≫ c) b
      (by rw [← Category.assoc, ha, Category.id_comp, hc])) = 0 ↔
      (Scheme.Modules.pullback x).map (conormalMap τ η a (𝟙 _) ha) = 0 := by
  rw [← conormal_post _ _ _ _ _ hc _ ha,← Category.assoc,Functor.map_comp,Functor.map_comp]
  let m := (Scheme.Modules.pullback x).map (conormalMap σ τ c b hc) ≫
    (Scheme.Modules.pullback x).map ((Scheme.Modules.pullbackId S).inv.app (conormal τ))
  have hm : IsIso m := by unfold m; infer_instance
  rw [← cancel_epi m,comp_zero]

end Vertical

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
