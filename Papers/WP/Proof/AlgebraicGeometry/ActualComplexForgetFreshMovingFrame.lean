import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFreshMoving

/-! Transport a fibre reading by the canonical base change before comparing cotangent frames. -/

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

def fibreFrame (t : k ⟶ (Z₁).prestable.curve)
    (E : (Pbk (t ≫ d₁)).obj (K C) ≅ unit k) :
    (Pbk t).obj (K Z₁) ≅ unit k := by
  let _ := separated C
  exact (Pbk t).mapIso (omegaBase C z).symm ≪≫
    (Scheme.Modules.pullbackComp t d₁).app (K C) ≪≫ E

theorem atFamily_fibre (E : (Pbk (u₁)).obj (K C) ≅ unit k) :
    letI := separated C
    letI : Smooth (Z₁).prestable.projection :=
      inferInstanceAs (Smooth (pullback.snd C.prestable.projection z))
    atFamily C z B s E =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
        (unitCoefficient ((fibreFrame C z B.point E).inv ≫ derivative B s)) := by
  let _ := separated C
  let _ : Smooth (Z₁).prestable.projection :=
    inferInstanceAs (Smooth (pullback.snd C.prestable.projection z))
  apply congrArg (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
  apply congrArg unitCoefficient
  simp only [fibreFrame,derivative,Omega.value,inFamily,movingIso,movingAdjunction,oldIso,
    Iso.trans_inv,Category.assoc]

end Vertical
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
