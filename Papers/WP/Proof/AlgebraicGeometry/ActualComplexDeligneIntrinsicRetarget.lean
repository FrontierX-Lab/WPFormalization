import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePointRetarget

/-! Conormal composition identifies the intrinsic derivative of the reindexed lift. -/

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

theorem intrinsic_retarget (ht : t ≫ C.prestable.projection = 𝟙 _)
    {W : StableMarkedCurveFamily k g (n + 1)}
    (c : W.prestable.curve ⟶ D.prestable.curve) (hc : W.prestable.marks 0 ≫ c = v) :
    intrinsic (t) ht (c ≫ a.iso.hom) (by rw [← Category.assoc,hc]) =
      (Scheme.Modules.pullbackComp v a.iso.hom).inv.app (K C) ≫ (P v).map (M₀).hom ≫
      intrinsic v hv c hc := by
  rw [← cancel_epi (pointAdjunction C (t) ht).hom]
  simp only [intrinsic,Iso.hom_inv_id_assoc]
  rw [← reassoc_of% (point_retarget a v hv ht)]
  rw [Iso.hom_inv_id_assoc,conormal_post]

end Vertical

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
