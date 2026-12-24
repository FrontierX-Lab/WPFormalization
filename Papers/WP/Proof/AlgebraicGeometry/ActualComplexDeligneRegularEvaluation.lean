import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneRegularCompare
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneRegularDiagonal
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFreshDiagonal

/-! Canonical scalar evaluation at every smooth fibre in a regular graph. -/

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
    (C : StableMarkedCurveFamily (aff R) g n)
    (z : k ⟶ aff R) [Smooth (cartesianStableFamily C z).prestable.projection]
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

set_option maxHeartbeats 470000 in
-- The canonical line and the pullback family are both evaluated on the specified graph.
theorem regular_compare_diagonal
    {W : C.prestable.curve.Opens} [Smooth (W.ι ≫ C.prestable.projection)]
    (hW : ∀ y, a y ∈ W) (x : k ⟶ aff N)
    (m : aff N ⟶ B.A.base)
    (f : pullback C.prestable.projection (a ≫ C.prestable.projection) ⟶
      (removed hr B.A).family.prestable.curve)
    (he : s₁ ≫ f = m ≫ m₁) [IsIso (conormalMap m₁ s₁ f m he)]
    (l : (Z₁).prestable.curve ⟶ pullback C.prestable.projection (a ≫ C.prestable.projection))
    (hl : B.point ≫ l = x ≫ s₁)
    (hp : l ≫ f = B.previous) (hc : x ≫ m = B.x) (hx : x ≫ a = u₁)
    (E : (Pbk a).obj (K C) ≅ unit (aff N))
    (hd : l ≫ r₁ = d₁) (hq : l ≫ p₁ = q₁ ≫ x) :
    complexPointEval x (unitCoefficient (E.inv ≫ Omega.value (change hr s)
      (asIso (conormalMap m₁ s₁ f m he) ≪≫ regularDiagonal C a hW))) =
      atFibre C z B s (Omega.readAt x hx E) := by
  exact regular_compare_at C z B s a hW x m f he l hl hp hc hx E
    (regular_graph_diagonal C a z hW x l B.point B.section_eq hd hq hl hx)

end Vertical
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
