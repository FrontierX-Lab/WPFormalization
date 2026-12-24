import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFreshScalarZero
import Papers.WP.Proof.AlgebraicGeometry.ActualDelignePulledFrameSectionImage

/-! The fresh cotangent derivative as the actual marked map on the fixed geometric fibre. -/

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


open WP.Geometry.ModuleHomSheaf.UnitPullback Position
open Deligne.Adjunction

local notation "Pbk" => Scheme.Modules.pullback
local notation "K" => actualStableCanonicalModuleLine_arbitraryBase


variable {S T U V W : Scheme.{0}}

private theorem left_unit (b : T ⟶ S) (M : S.Modules) :
    (Scheme.Modules.pullbackComp b (𝟙 S)).hom.app M =
      (Pbk b).map ((Scheme.Modules.pullbackId S).hom.app M) := by
  have he : (Scheme.Modules.pullbackComp b (𝟙 S)).hom =
      (Functor.isoWhiskerRight (Scheme.Modules.pullbackId S) (Pbk b)).hom ≫
        (Pbk b).leftUnitor.hom :=
    congr_arg Iso.hom (SheafOfModules.pullback_id_comp.{0} b.toRingCatSheafHom)
  have h := congrArg (fun a => a.app M) he
  change (Scheme.Modules.pullbackComp b (𝟙 S)).hom.app M =
    (Pbk b).map ((Scheme.Modules.pullbackId S).hom.app M) ≫ 𝟙 _ at h
  exact h.trans (Category.comp_id ((Pbk b).map ((Scheme.Modules.pullbackId S).hom.app M)))

theorem before (σ : S ⟶ U) (τ : S ⟶ V) (η : T ⟶ W)
    (c : V ⟶ U) (hc : τ ≫ c = 𝟙 _ ≫ σ)
    (f : W ⟶ V) (b : T ⟶ S) (hf : η ≫ f = b ≫ τ) :
    (Pbk b).map ((Scheme.Modules.pullbackId S).inv.app (conormal σ)) ≫
      (Pbk b).map (conormalMap σ τ c (𝟙 _) hc) ≫ conormalMap τ η f b hf =
      conormalMap σ η (f ≫ c) b (by
        rw [← Category.assoc,hf,Category.assoc,hc,Category.id_comp]) := by
  rw [conormal_comp,left_unit,← Functor.map_comp_assoc,Iso.inv_hom_id_app,
    CategoryTheory.Functor.map_id,Category.id_comp]
  rfl

end Vertical

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
