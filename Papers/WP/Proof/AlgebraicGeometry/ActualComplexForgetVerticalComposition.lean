import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDerivativeIntrinsic
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFibreExists

/-! Vanishings of pulled conormal maps in composite diagrams of sections. -/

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
local notation:max "aff " R:max => Spec (CommRingCat.of R)

variable {A B C D S T U V W X : Scheme.{0}}

local notation "P" => Scheme.Modules.pullback

theorem twice {M N : A.Modules} (f : M ⟶ N) (b : S ⟶ A) (x : T ⟶ S) :
    (P x).map ((P b).map f) = 0 ↔ (P (x ≫ b)).map f = 0 := by
  let α := Scheme.Modules.pullbackComp x b
  have he : (P x).map ((P b).map f) ≫ α.hom.app N =
      α.hom.app M ≫ (P (x ≫ b)).map f := α.hom.naturality f
  rw [← cancel_mono (α.hom.app N),he,zero_comp,← cancel_epi (α.hom.app M),comp_zero]

theorem post (σ : A ⟶ B) (τ : S ⟶ C) (η : S ⟶ U)
    (c : C ⟶ B) (b : S ⟶ A) (hc : τ ≫ c = b ≫ σ)
    (a : U ⟶ C) (ha : η ≫ a = 𝟙 _ ≫ τ)
    (x : T ⟶ S) (h : IsIso (conormalMap σ τ c b hc)) :
    (P x).map (conormalMap σ η (a ≫ c) b
      (by rw [← Category.assoc, ha, Category.id_comp, hc])) = 0 ↔
      (P x).map (conormalMap τ η a (𝟙 _) ha) = 0 := by
  rw [← conormal_post _ _ _ _ _ hc _ ha,← Category.assoc,Functor.map_comp]
  let m := conormalMap σ τ c b hc ≫ (Scheme.Modules.pullbackId S).inv.app (conormal τ)
  have hm : IsIso m := by unfold m; infer_instance
  rw [← cancel_epi ((P x).map m),comp_zero]

theorem pre (σ : A ⟶ B) (τ : A ⟶ C) (η : S ⟶ U)
    (c : C ⟶ B) (hc : τ ≫ c = 𝟙 A ≫ σ)
    (a : U ⟶ C) (b : S ⟶ A) (ha : η ≫ a = b ≫ τ)
    (x : T ⟶ S) (h : IsIso (conormalMap τ η a b ha)) :
    (P x).map (conormalMap σ η (a ≫ c) b
      (by rw [← Category.assoc, ha, Category.assoc, hc, Category.id_comp])) = 0 ↔
      (P (x ≫ b)).map (conormalMap σ τ c (𝟙 _) hc) = 0 := by
  rw [← twice]
  have he : ∀ (b' : S ⟶ A) (hη : η ≫ a ≫ c = b' ≫ σ), b' = b →
      ((P x).map (conormalMap σ η (a ≫ c) b' hη) = 0 ↔
        (P x).map (conormalMap σ η (a ≫ c) b
          (by rw [← Category.assoc,ha,Category.assoc,hc,Category.id_comp])) = 0) := by
    rintro _ _ rfl
    rfl
  rw [← he (b ≫ 𝟙 _) (compositeSquare σ τ η c (𝟙 _) hc a b ha) (Category.comp_id b)]
  let κ₀ := (Scheme.Modules.pullbackComp b (𝟙 _)).hom.app (conormal σ)
  rw [← cancel_epi ((P x).map κ₀),comp_zero,← Functor.map_comp, ← conormal_comp,
    Functor.map_comp,← cancel_mono ((P x).map (conormalMap τ η a b ha)),zero_comp]

end Vertical

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
