import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetCanonicalTransition

/-! Canonical line readout commutes with evaluation on any test scheme. -/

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


namespace Omega

open Opposite WP.Geometry.ModuleHomSheaf.UnitPullback

variable {X T S : Scheme.{0}} [X.IsSeparated] {q : X ⟶ k}
    (A : ∀ x : X, ActualRelativeCanonicalModuleFrame q x) (r : X)
    (t : T ⟶ X)

local notation "K" => actualCanonicalModuleAtlasLine A
local notation "P" => Scheme.Modules.pullback
local notation "J" => Scheme.Modules.pullbackPushforwardAdjunction
local notation "O" => ActualRelativeCanonicalModuleFrame.originalOpen (A r)


theorem adjoint (a : (P t).obj (K) ⟶ unit T) (y : S ⟶ T) (V : X.Opens) (x : Γ((K),V)) :
    ((J (y ≫ t)).homEquiv _ _ ((Scheme.Modules.pullbackComp y t).inv.app (K) ≫
      (P y).map a ≫ (unitPullbackIso y).hom)).app V x =
        y.app (t ⁻¹ᵁ V) (((J t).homEquiv _ _ a).app V x) := by
  have hu : (J y).homEquiv _ _ (unitPullbackIso y).hom =
      SheafOfModules.unitToPushforwardObjUnit y.toRingCatSheafHom := Equiv.apply_symm_apply _ _
  rw [actualModulePullbackAdjoint_comp,CategoryTheory.Adjunction.homEquiv_naturality_left,hu,
    CategoryTheory.Adjunction.homEquiv_naturality_right]
  simp only [Scheme.Modules.Hom.comp_app,Scheme.Modules.pushforwardComp_hom_app_app,
    Scheme.Modules.pushforward_map_app]
  rfl

theorem pull (h : ⊤ ≤ t ⁻¹ᵁ O) (a : (P t).obj (K) ⟶ unit T)
    (y : S ⟶ T) (z : S ⟶ X) (hz : ⊤ ≤ z ⁻¹ᵁ O) (he : y ≫ t = z)
    (b : (P z).obj (K) ⟶ unit S)
    (hb : (Scheme.Modules.pullbackComp y t).hom.app (K) ≫
        (Scheme.Modules.pullbackCongr he).hom.app (K) ≫ b =
      (P y).map a ≫ (unitPullbackIso y).hom) :
    read A r z hz b = y.appTop (read A r t h a) := by
  subst z
  have h₀ : b = (Scheme.Modules.pullbackComp y t).inv.app (K) ≫
      (P y).map a ≫ (unitPullbackIso y).hom := by
    rw [← hb,Iso.inv_hom_id_app_assoc]
    exact (Category.id_comp b).symm
  subst b
  let E := actualCanonicalModuleAtlasLine_sectionFrame A (le_refl (O))
  have hu := eval_top A r (y ≫ t) hz ((Scheme.Modules.pullbackComp y t).inv.app (K) ≫
      (P y).map a ≫ (unitPullbackIso y).hom) le_rfl hz (E.symm 1)
  have hv := eval_top A r t h a le_rfl h (E.symm 1)
  rw [show actualCanonicalModuleAtlasLine_sectionFrame A le_rfl (E.symm 1) = 1 from
    E.apply_symm_apply _] at hu hv
  rw [map_one ((y ≫ t).appLE _ ⊤ hz).hom,one_mul] at hu
  rw [map_one (t.appLE _ ⊤ h).hom,one_mul] at hv
  rw [← hu,← hv,adjoint]
  have hm : y.app (t ⁻¹ᵁ O) ≫ S.presheaf.map (homOfLE hz).op =
      T.presheaf.map (homOfLE h).op ≫ y.appTop := (y.naturality (homOfLE h).op).symm
  exact ConcreteCategory.congr_hom hm _

end Omega

end Vertical

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
