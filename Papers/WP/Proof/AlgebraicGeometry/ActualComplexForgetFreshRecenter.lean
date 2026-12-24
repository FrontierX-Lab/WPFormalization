import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFreshMovingFrame

/-! Recenter the derivative at a common point of the geometric fibre. -/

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


local notation "omegaBase" => actualStableCanonicalModuleLine_baseChangeIso_arbitraryBase

variable {hr : 2 < 2 * g + n} {R : Type} [CommRing R]
    (C : StableMarkedCurveFamily (aff R) g n) [Smooth C.prestable.projection]
    (z : k ⟶ aff R)
    (B : Lift hr (cartesianStableFamily C z))
    (s : unit B.A.base ≅ markedCotangent B.A.family 0)
local notation "Z₁" => cartesianStableFamily C z
local notation "d₁" => pullback.fst C.prestable.projection z
local notation "u₁" => B.point ≫ d₁

variable (t : k ⟶ (cartesianStableFamily C z).prestable.curve)
    (ht : t ≫ pullback.snd C.prestable.projection z = 𝟙 _)
    (E : (Scheme.Modules.pullback (t ≫ pullback.fst C.prestable.projection z)).obj
      (actualStableCanonicalModuleLine_arbitraryBase C) ≅ unit k)

def centered (he : B.point = t) : ℂ := by
  let _ := separated C
  let _ : Smooth (Z₁).prestable.projection :=
    inferInstanceAs (Smooth (pullback.snd C.prestable.projection z))
  exact (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
    (unitCoefficient ((fibreFrame C z t E).inv ≫ intrinsic t ht B.contract he ≫
      (Deligne.pulledFrame B.A.family B.x 0 s).inv))

theorem recenter (he : B.point = t) (h : (u₁) = t ≫ d₁) :
    atFamily C z B s ((Scheme.Modules.pullbackCongr h).app (K C) ≪≫ E) =
      centered C z B s t ht E he := by
  subst t
  let _ := separated C
  let _ : Smooth (Z₁).prestable.projection :=
    inferInstanceAs (Smooth (pullback.snd C.prestable.projection z))
  have hh : derivative B s = intrinsic B.point ht B.contract rfl ≫
      (Deligne.pulledFrame B.A.family B.x 0 s).inv := by
    rw [← cancel_mono (Deligne.pulledFrame B.A.family B.x 0 s).hom,relative_formula,
      Category.assoc,Iso.inv_hom_id,Category.comp_id]
    rfl
  rw [show (Scheme.Modules.pullbackCongr h).app (K C) = Iso.refl _ from rfl,
    Iso.refl_trans, atFamily_fibre,hh]
  rfl

end Vertical
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
