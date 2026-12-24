import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDerivativeJet

/-! Detecting invertibility of a conormal map after a second change of base. -/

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

theorem twice {M N : A.Modules} (f : M ⟶ N) (b : S ⟶ A) (x : T ⟶ S) :
    IsIso ((P x).map ((P b).map f)) ↔ IsIso ((P (x ≫ b)).map f) := by
  let α := Scheme.Modules.pullbackComp x b
  have he := α.hom.naturality f
  constructor
  · intro h
    have h' : IsIso (α.hom.app M ≫ (P (x ≫ b)).map f) := by
      rw [← he]
      exact inferInstanceAs (IsIso ((P x).map ((P b).map f) ≫ α.hom.app N))
    exact IsIso.of_isIso_comp_left (α.hom.app M) _
  intro h
  have h' : IsIso ((P x).map ((P b).map f) ≫ α.hom.app N) := by
    rw [show (P x).map ((P b).map f) ≫ α.hom.app N = _ from he]
    exact inferInstanceAs (IsIso (α.hom.app M ≫ (P (x ≫ b)).map f))
  exact IsIso.of_isIso_comp_right _ (α.hom.app N)

theorem pre (σ : A ⟶ B) (τ : A ⟶ C) (η : S ⟶ U)
    (c : C ⟶ B) (hc : τ ≫ c = 𝟙 A ≫ σ)
    (a : U ⟶ C) (b : S ⟶ A) (ha : η ≫ a = b ≫ τ)
    (x : T ⟶ S) (h : IsIso (conormalMap τ η a b ha)) :
    IsIso ((P x).map (conormalMap σ η (a ≫ c) b
      (by rw [← Category.assoc, ha, Category.assoc, hc, Category.id_comp]))) ↔
      IsIso ((P (x ≫ b)).map (conormalMap σ τ c (𝟙 _) hc)) := by
  rw [← twice]
  have e := conormal_comp σ τ η c (𝟙 _) hc a b ha
  let m := conormalMap σ η (a ≫ c) (b ≫ 𝟙 _) (compositeSquare σ τ η c (𝟙 _) hc a b ha)
  have hm : ∀ (b' : S ⟶ A) (hη : η ≫ a ≫ c = b' ≫ σ), b' = b → (
      IsIso ((P x).map (conormalMap σ η (a ≫ c) b' hη)) ↔
        IsIso ((P x).map (conormalMap σ η (a ≫ c) b
        (by rw [← Category.assoc,ha,Category.assoc,hc,Category.id_comp])))) := by
    rintro _ _ rfl
    rfl
  rw [← hm (b ≫ 𝟙 _) (compositeSquare σ τ η c (𝟙 _) hc a b ha) (Category.comp_id b)]
  let κ₀ := (Scheme.Modules.pullbackComp b (𝟙 _)).hom.app (conormal σ)
  have he : (P x).map ((P b).map (conormalMap σ τ c (𝟙 _) hc)) ≫
      (P x).map (conormalMap τ η a b ha) = (P x).map κ₀ ≫ (P x).map m := by
    rw [← Functor.map_comp,← Functor.map_comp,e]
  constructor
  · intro h'
    let _ : IsIso ((P x).map m) := h'
    have h'' : IsIso ((P x).map ((P b).map (conormalMap σ τ c (𝟙 _) hc)) ≫
        (P x).map (conormalMap τ η a b ha)) := by rw [he]; unfold κ₀; infer_instance
    exact IsIso.of_isIso_comp_right _ ((P x).map (conormalMap τ η a b ha))
  intro h'
  have h'' : IsIso ((P x).map κ₀ ≫ (P x).map m) := by rw [← he]; infer_instance
  exact IsIso.of_isIso_comp_left ((P x).map κ₀) _

end Derivative


end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
