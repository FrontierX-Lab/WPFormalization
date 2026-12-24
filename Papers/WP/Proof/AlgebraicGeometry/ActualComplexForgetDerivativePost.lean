import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDerivativePre

/-! Comparison of invertibility at a test point before and after changing frames. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.SectionConormal.BaseChange WP.Geometry.IntrinsicConormalMatching.Coherence

namespace Derivative

variable {A B C D S T U V W X : Scheme.{0}}


local notation "P" => Scheme.Modules.pullback

theorem post (σ : A ⟶ B) (τ : S ⟶ C) (η : S ⟶ U)
    (c : C ⟶ B) (b : S ⟶ A) (hc : τ ≫ c = b ≫ σ)
    (a : U ⟶ C) (ha : η ≫ a = 𝟙 _ ≫ τ)
    (x : T ⟶ S) (h : IsIso (conormalMap σ τ c b hc)) :
    IsIso ((P x).map (conormalMap σ η (a ≫ c) b
      (by rw [← Category.assoc, ha, Category.id_comp, hc]))) ↔
      IsIso ((P x).map (conormalMap τ η a (𝟙 _) ha)) := by
  rw [← conormal_post _ _ _ _ _ hc _ ha,← Category.assoc,Functor.map_comp]
  let m := conormalMap σ τ c b hc ≫ (Scheme.Modules.pullbackId S).inv.app (conormal τ)
  have hm : IsIso m := by unfold m; infer_instance
  constructor
  · intro h'
    exact IsIso.of_isIso_comp_left ((P x).map m) _
  intro h'
  infer_instance

theorem image_iso (σ : A ⟶ B) (τ : S ⟶ C) (r : unit A ≅ conormal σ)
    (p : C ⟶ B) (b : S ⟶ A) (h : τ ≫ p = b ≫ σ)
    (h' : IsIso (image σ τ r p b h)) : IsIso (conormalMap σ τ p b h) := by
  unfold image at h'
  exact IsIso.of_isIso_comp_left (framePullback b r).hom _

theorem jet_iso (σ : A ⟶ B) (τ : S ⟶ C) (r : unit A ≅ conormal σ)
    (p : C ⟶ B) (b : S ⟶ A) (h : τ ≫ p = b ≫ σ) (s : unit S ≅ conormal τ)
    (x : T ⟶ S) :
    IsIso ((P x).map (image σ τ r p b h ≫ s.inv)) ↔
      IsIso ((P x).map (conormalMap σ τ p b h)) := by
  rw [image,Functor.map_comp,Functor.map_comp]
  constructor
  · intro h'
    have h'' := IsIso.of_isIso_comp_right
      ((P x).map (framePullback b r).hom ≫ (P x).map (conormalMap σ τ p b h)) ((P x).map s.inv)
    exact IsIso.of_isIso_comp_left ((P x).map (framePullback b r).hom) _
  intro h'
  infer_instance

end Derivative


end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
