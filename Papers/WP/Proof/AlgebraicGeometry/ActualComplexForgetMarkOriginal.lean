import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkLogValue
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkDense

/-! The actual scalar quotient agrees with the intrinsic value off the marked sections. -/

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

open Metric

variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    {F : Projection (stableSystem hr) Q P} {C : StableMarkedCurveFamily k g n}


namespace Patch

variable {j : Index Y} {x : Model d}
    (D : Patch F (P.curve j x)) (R : P.Pairs) (hx : x ∈ (P j).coordinates.domain)

local notation "J" => F.onIndex D.i
local notation "A" => R J j

local notation:max "pt " B:max => Spec (CommRingCat.of B)
variable {B : Type} [CommRing B] (p : pt B ⟶ (P.family j).base)
    (s : Model d → Point (pt B))
    (hs : ∀ᶠ y in 𝓝 x, s y ≫ p = (P j).coordinates.point y)
local notation "pr" => PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (P.family j)))
local notation "t" => lifted D R hx p s hs

local notation "C₀" => Pieces.curve P j x
local notation "G" => cartesianStableFamily (StableMarkedFamilyOver.family (P.family j)) p

open Deligne.MarkTest


local notation "L" => MarkedChartSpan.right (ComparisonChart.span (Landing.chart (F D.i)))
local notation "M" => MarkedChartSpan.left (Pair.span A)
local notation "B₁" => pullback.fst L M
local notation "V₁" => pullback.snd L M

open Vertical Position
local notation "E₁" => ComparisonChart.span (Landing.chart (F D.i))
local notation "E₂" => Pair.span A
local notation "σ" => pullback.snd pr p
local notation "ρ" => pullback.fst pr p



local notation "Q₁" => Pieces.family Q D.i
local notation "L₁" => MarkedChartSpan.left E₁
open Deligne.Adjunction


open Deligne.Split.Vanishing
local notation "𝒜" => actualStableLogarithmicFiniteFrames_arbitraryBase G
local notation "𝒳" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable G)
local notation "𝒪" => charts G
local notation "K₁" => actualStableCanonicalModuleLine_arbitraryBase G

theorem onGraph_reads {N : Type} [CommRing N] (V : (𝒳).affineOpens)
    (m : (K₁).over V.val ≅ SheafOfModules.unit ((𝒳).ringCatSheaf.over V.val))
    (l : pt N ⟶ V.val.toScheme) :
    Omega.Reads m (l ≫ V.val.ι) (onGraph p V m l) := by
  have h := Omega.over_reads m l rfl
  have he : Omega.overFrame m l rfl = onGraph p V m l := by
    unfold Omega.overFrame
    rw [show (Scheme.Modules.pullbackCongr rfl).app K₁ =
      Iso.refl ((Scheme.Modules.pullback (l ≫ V.val.ι)).obj K₁) from rfl, Iso.refl_trans]
    rfl
  rw [he] at h
  exact h

end Patch
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
