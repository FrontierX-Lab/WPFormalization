import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFreshMoving
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetGraphSpecialCoefficient
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkReadout

/-! Read the moving scalar at a point by means of its geometric fibre. -/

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

variable {N : Type} [CommRing N] (a : aff N ⟶ C.prestable.curve)
local notation "s₁" => graphPoint C a
local notation "r₁" => pullback.fst C.prestable.projection (a ≫ C.prestable.projection)
local notation "p₁" => pullback.snd C.prestable.projection (a ≫ C.prestable.projection)
local notation "q₁" => pullback.snd C.prestable.projection z
local notation "m₁" => mark hr B.A

set_option maxHeartbeats 650000 in
-- The canonical line and the pullback family are both evaluated on the specified graph.
theorem compare_at (x : k ⟶ aff N)
    (m : aff N ⟶ B.A.base)
    (f : pullback C.prestable.projection (a ≫ C.prestable.projection) ⟶
      (removed hr B.A).family.prestable.curve)
    (he : s₁ ≫ f = m ≫ m₁) [IsIso (conormalMap m₁ s₁ f m he)]
    (l : (Z₁).prestable.curve ⟶ pullback C.prestable.projection (a ≫ C.prestable.projection))
    (hl : B.point ≫ l = x ≫ s₁)
    (hp : l ≫ f = B.previous) (hc : x ≫ m = B.x) (hx : x ≫ a = u₁)
    (E : (Pbk a).obj (K C) ≅ unit (aff N))
    (h : conormalMap s₁ B.point l x hl ≫ (movingAdjunction C z B.point B.section_eq).hom =
      (Pbk x).map (diagonalAdjunction C a).hom ≫
        (Scheme.Modules.pullbackComp x a).hom.app (K C) ≫
        (Scheme.Modules.pullbackCongr hx).hom.app (K C)) :
    complexPointEval x (unitCoefficient (E.inv ≫ Omega.value (change hr s)
      (asIso (conormalMap m₁ s₁ f m he) ≪≫ diagonalAdjunction C a))) =
      atFamily C z B s (Omega.readAt x hx E) := by
  let _ := separated C
  let _ : Smooth (Z₁).prestable.projection :=
    inferInstanceAs (Smooth (pullback.snd C.prestable.projection z))
  let _ : IsIso (conormalMap m₁ B.point B.previous B.x B.marked_square.w) := previous_iso B
  exact congrArg (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
    (specialized_coefficient m₁ s₁ B.point f m he l x hl B.previous B.x B.marked_square.w
      hp hc (K C) a (u₁) hx (diagonalAdjunction C a)
      (movingAdjunction C z B.point B.section_eq) h (change hr s) E)

end Vertical
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
