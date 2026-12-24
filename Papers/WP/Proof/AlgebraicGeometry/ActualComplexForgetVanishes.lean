import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetTailScale
import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleMarkedConormalSheaf

/-! The vanishing scheme of the differential in arbitrary cartesian comparison diagrams. -/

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

variable {A B C D S T U V W X : Scheme.{0}}

local notation "P" => Scheme.Modules.pullback

def Vanishes (x : T ⟶ S) {σ : S ⟶ C} {τ : S ⟶ D} {c : D ⟶ C}
    (h : τ ≫ c = σ) : Prop :=
  (P x).map (conormalMap σ τ c (𝟙 _) (h.trans (Category.id_comp _).symm)) = 0

theorem square (x : T ⟶ S) {σ : S ⟶ C} {τ : S ⟶ D} {c : D ⟶ C}
    (h : τ ≫ c = σ) {σ' : U ⟶ V} {τ' : U ⟶ W} {c' : W ⟶ V}
    (h' : τ' ≫ c' = σ') (u : C ⟶ V) (v : D ⟶ W) (b : S ⟶ U)
    (hu : σ ≫ u = b ≫ σ') (hv : τ ≫ v = b ≫ τ') (he : c ≫ u = v ≫ c')
    (hi : IsIso (conormalMap σ' σ u b hu))
    (hj : IsIso (conormalMap τ' τ v b hv)) :
    Vanishes x h ↔ Vanishes (x ≫ b) h' := by
  have h₁ := post σ' σ τ u b hu c (h.trans (Category.id_comp _).symm) x hi
  have h₂ := pre σ' τ' τ c' (h'.trans (Category.id_comp _).symm) v b hv x hj
  rw [Derivative.align he] at h₁
  exact h₁.symm.trans h₂

theorem same_base (x : T ⟶ S) {σ : S ⟶ C} {τ : S ⟶ D} {c : D ⟶ C}
    (h : τ ≫ c = σ) {σ' : S ⟶ V} {τ' : S ⟶ W} {c' : W ⟶ V}
    (h' : τ' ≫ c' = σ') (u : C ⟶ V) (v : D ⟶ W)
    (hu : σ ≫ u = σ') (hv : τ ≫ v = τ') (he : c ≫ u = v ≫ c')
    (hi : IsIso (conormalMap σ' σ u (𝟙 _) (hu.trans (Category.id_comp _).symm)))
    (hj : IsIso (conormalMap τ' τ v (𝟙 _) (hv.trans (Category.id_comp _).symm))) :
    Vanishes x h ↔ Vanishes x h' := by
  simpa only [Category.comp_id] using square x h h' u v (𝟙 _)
    (hu.trans (Category.id_comp _).symm) (hv.trans (Category.id_comp _).symm) he hi hj

theorem open_iso {p : B ⟶ S} [IsSeparated p] (σ : S ⟶ B) (hp : σ ≫ p = 𝟙 _)
    (v : C ⟶ B) [IsOpenImmersion v] (τ : S ⟶ C) (hv : τ ≫ v = σ)
    [IsAffine S] [IsLocallyNoetherian C] :
    IsIso (conormalMap σ τ v (𝟙 _) (hv.trans (Category.id_comp _).symm)) := by
  let _ : IsClosedImmersion (σ ≫ p) := hp.symm ▸ inferInstanceAs (IsClosedImmersion (𝟙 S))
  let _ : IsClosedImmersion σ := IsClosedImmersion.of_comp _ p
  let _ : IsClosedImmersion (τ ≫ v) := hv.symm ▸ inferInstanceAs (IsClosedImmersion σ)
  let _ : IsClosedImmersion τ := IsClosedImmersion.of_comp _ v
  exact actualEtaleMarkedConormal_map_isIso p (v ≫ p) σ τ v hp
    (by rw [← Category.assoc,hv,hp]) hv rfl

end Vertical

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
