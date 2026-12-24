import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePassageOpen
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePassageWindowBound

/-! Local analytic representatives through a limiting comparison of charts. -/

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

namespace Passage

variable (F : Projection (stableSystem hr) Q P) (R : P.Pairs)
    (i : Index Z) (j : Index Y) {x : Model d}

local notation "J" => F.onIndex i
local notation "A" => R J j

local notation "L" => MarkedChartSpan.right (ComparisonChart.span (Landing.chart (F i)))
local notation "M" => MarkedChartSpan.left (Pair.span A)
local notation "B" => pullback.fst L M
local notation "V" => pullback.snd L M

local notation "N" => MarkedChartSpan.right (Pair.span A)
local notation "G" => StableMarkedFamilyOver.family (P.family j)

local notation "o" => IsLocalRing.closedPoint ℂ


local notation "π" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable G)
local notation:max "pt " R₀:max => Spec (CommRingCat.of R₀)
variable {R₀ : Type} [CommRing R₀] (p : pt R₀ ⟶ (P.family j).base) [IsOpenImmersion p]
local notation "ρ" => pullback.fst π p
local notation "σ" => pullback.snd π p

theorem local_route {y : Model e} (hy : y ∈ (Q i).coordinates.domain)
    {w : Point (pullback L M)} (hb : w ≫ B = (F i).point y)
    (hc : w ≫ V ≫ N = (P j).coordinates.point x)
    {s : Point (pt R₀)} (hs : s ≫ p = (P j).coordinates.point x) :
    letI := (A).affine
    letI := (P J).affine
    ∃ (γ : Model e → Point (pullback L M)) (q : Model e → Point (pullback π p)),
      PointLift B (F i).point y w γ ∧
      ∀ᶠ z in 𝓝 y, γ z ≫ place F R i j = q z ≫ ρ := by
  classical
  let _ := (A).affine
  let _ := (A).left
  let _ := (P J).affine
  let _ := (P j).affine
  obtain ⟨γ, hγ⟩ := affine_lift B ((F i).regular _ hy) hb
  have he : s ≫ p = γ y ≫ V ≫ N := by rw [hγ.at_center, hc, hs]
  obtain ⟨a, ha⟩ := affine_lift p (hγ.analytic.comp (V ≫ N)) he
  have hp : ∀ᶠ z in 𝓝 y, (γ z ≫ place F R i j) ≫ π = a z ≫ p := by
    filter_upwards [ha.projects] with z hz
    rw [Category.assoc, place_base, hz]
  let b := pullback.lift _ _ hp.self_of_nhds
  let q := fun z => if h : (γ z ≫ place F R i j) ≫ π = a z ≫ p then
    pullback.lift _ _ h else b
  refine ⟨γ, q, hγ, ?_⟩
  filter_upwards [hp] with z hz
  rw [show q z = pullback.lift _ _ hz from dite_eq_left hz, pullback.lift_fst]

theorem along_route {z : Point (pullback L M)} {q : Point (pullback π p)}
    (hc : z ≫ V ≫ N = (P j).coordinates.point x)
    (hq : z ≫ place F R i j = q ≫ ρ)
    {s : Point (pt R₀)} (hs : s ≫ p = (P j).coordinates.point x) :
    q ≫ σ = s := by
  apply (cancel_mono p).mp
  rw [Category.assoc, ← pullback.condition, ← Category.assoc, ← hq, Category.assoc,
    place_base, hc, hs]

end Passage
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
