import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneImageUnit
import Papers.WP.Proof.AlgebraicGeometry.ActualDelignePointTransport

/-! Point adjunction on a fixed geometric base under an isomorphism of the underlying curves. -/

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


open Deligne.Split.Vanishing ArbitraryLogarithmic

local notation "P" => Scheme.Modules.pullback
local notation "α₀" => Scheme.ΓSpecIso (CommRingCat.of ℂ)
local notation "L" => actualStableCanonicalLogarithmicLine_arbitraryBase
local notation "K" => actualStableCanonicalModuleLine_arbitraryBase
local notation "A" => actualStableLogarithmicFiniteFrames_arbitraryBase
local notation "I" C => actualStableMarkedLogarithmicTwist_inclusion C (K C)

variable {C D : StableMarkedCurveFamily k g n}
    [Smooth C.prestable.projection] [Smooth D.prestable.projection] (a : D ⟶ C)
    (v : k ⟶ D.prestable.curve) (hv : v ≫ D.prestable.projection = 𝟙 _)

local notation "M₀" => actualStableCanonicalModuleLine_familyIso_arbitraryBase
    (F := C) (H := D) a
local notation "t" => v ≫ Iso.hom (MarkedFamilyIso.iso a)
local notation "pI" => Scheme.Modules.pullbackId k

private theorem unit_path {X S : Scheme.{0}} (q : S ⟶ X) (M : X.Modules) :
    (Scheme.Modules.pullbackComp (𝟙 _) q).hom.app M =
      (Scheme.Modules.pullbackId S).hom.app ((P q).obj M) := by
  have he := congr_arg Iso.hom (SheafOfModules.pullback_comp_id.{0} q.toRingCatSheafHom)
  have h₁ := congrArg (fun b => b.app M) he
  exact h₁

theorem point_retarget (ht : t ≫ C.prestable.projection = 𝟙 _) :
    (pI).inv.app (conormal t) ≫ conormalMap (t) v a.iso.hom (𝟙 _) (Category.id_comp _).symm ≫
      (pointAdjunction D v hv).hom =
    (pointAdjunction C (t) ht).hom ≫
      (Scheme.Modules.pullbackComp v a.iso.hom).inv.app (K C) ≫ (P v).map (M₀).hom := by
  rw [point_family (t) ht a v hv (Category.id_comp _).symm,
    ← Category.assoc,← (pI).inv.naturality]
  simp only [Deligne.Sections.induced,Iso.app_hom,Iso.app_inv,unit_path,Category.assoc,
    Iso.inv_hom_id_app_assoc]
  rfl

end Vertical

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
