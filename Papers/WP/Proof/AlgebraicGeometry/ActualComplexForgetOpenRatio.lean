import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetOpenImage
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetCanonicalSpecialise
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkFibreValue

/-! At a geometric point a nonzero coefficient gives an invertible map. -/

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

namespace Omega
open Opposite WP.Geometry.ModuleHomSheaf.Gluing
local notation "P" => Scheme.Modules.pullback
local notation "J" => Scheme.Modules.pullbackPushforwardAdjunction
variable {M N : (k).Modules} (E : M ≅ unit k) (F : N ≅ unit k)
    (f : M ⟶ N)

local notation "α" => Scheme.ΓSpecIso (CommRingCat.of ℂ)

def scalarOf : ℂ := (α).hom (unitCoefficient (E.inv ≫ f ≫ F.hom))

theorem iso_of_ne (h : scalarOf E F f ≠ 0) : IsIso f := by
  let e := α
  let a := unitCoefficient (E.inv ≫ f ≫ F.hom)
  have he : (e.inv.hom.comp e.hom.hom) a = a := ConcreteCategory.congr_hom e.hom_inv_id a
  have hf : IsUnit (e.hom.hom a) := isUnit_iff_ne_zero.mpr h
  have hu : IsUnit a := he ▸ hf.map e.inv.hom
  have hd := (Derivative.unit_iff _).mp hu
  have hi := IsIso.of_isIso_comp_left E.inv (f ≫ F.hom)
  exact IsIso.of_isIso_comp_right _ F.hom

theorem factor [IsIso f] (a : M ⟶ unit k) :
    scalarOf E F f * (α).hom (unitCoefficient (((asIso f ≪≫ F).inv) ≫ a)) =
      (α).hom (unitCoefficient (E.inv ≫ a)) := by
  rw [scalarOf,← map_mul (α).hom.hom,← unitCoefficient_comp]
  simp only [Iso.trans_inv,asIso_inv,Category.assoc,Iso.hom_inv_id_assoc,
    IsIso.hom_inv_id_assoc]

end Omega
end Vertical
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
