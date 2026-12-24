import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetGraphReading
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFreshTransport
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneMovingAdjunction

/-! Move a fixed contraction coefficient into the canonical line of the ambient curve. -/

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

def movingIso :
    (Pbk B.x).obj (conormal (mark hr B.A)) ≅ (Pbk (u₁)).obj (K C) := by
  let _ := separated C
  let _ : Smooth (Z₁).prestable.projection :=
    inferInstanceAs (Smooth (pullback.snd C.prestable.projection z))
  let _ : IsIso (conormalMap (mark hr B.A) B.point B.previous B.x B.marked_square.w) :=
    previous_iso B
  exact asIso (conormalMap (mark hr B.A) B.point B.previous B.x B.marked_square.w) ≪≫
    movingAdjunction C z B.point B.section_eq

def inFamily : (Pbk (u₁)).obj (K C) ⟶ unit k :=
  Omega.value (change hr s) (movingIso C z B)

def atFamily (E : (Pbk (u₁)).obj (K C) ≅ unit k) : ℂ :=
  (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (unitCoefficient (E.inv ≫ inFamily C z B s))

end Vertical
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
