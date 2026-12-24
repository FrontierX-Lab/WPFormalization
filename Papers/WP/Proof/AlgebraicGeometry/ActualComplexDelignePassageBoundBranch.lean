import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePassageInner

/-! Uniform bounds for readings along one analytic branch of the comparison. -/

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

open Deligne Deligne.Symbol Deligne.Split.Vanishing Moving
open Fibre.System System.FrameGauge

local notation:max "pt " K₀:max => Spec (CommRingCat.of K₀)
local notation "base" => StableMarkedFamilyOver.family (P.family j)
local notation "π" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "C₀" => Pieces.curve P j x

variable (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    [∀ a, SmoothOfRelativeDimension d (Y a).ground]
    [∀ a, LocallyOfFiniteType (Z a).ground]
    {V : Q.Pairs} (m : Hermitian.Metric (line V 0))
    {k₀ : DetFrames P} {W : NormalWindow k₀ j}

variable {B : Type} [CommRing B] {x₀ : Model d}
    (D : Symbol.Germ B (k₀ j) (P j).coordinates x₀)
    (q : Model e → Point (pullback (P.family j).family.prestable.projection D.p))
    (t : Fin (actualStableLogarithmicFiniteFrames_arbitraryBase
      (cartesianStableFamily (P.family j).family D.p)).size)
    (u : Model e → ℂ)

local notation "ρ" => pullback.fst π (Symbol.Germ.p D)
local notation "σ" => pullback.snd π (Symbol.Germ.p D)
local notation "Φ" => field (P := P) i j (Symbol.Germ.p D) q m t u

def BoundedPair (both : Prop) (c a b : ℝ) : Prop :=
  (‖a‖ < c ∨ ‖b‖ < c) ∧ (both → ‖a‖ < c ∧ ‖b‖ < c)

theorem BoundedPair.mono {both : Prop} {c d' a b : ℝ} (h : BoundedPair both c a b)
    (hc : c ≤ d') : BoundedPair both d' a b :=
  ⟨h.1.imp (fun h' => h'.trans_le hc) (fun h' => h'.trans_le hc),
    fun h' => ⟨(h.2 h').1.trans_le hc, (h.2 h').2.trans_le hc⟩⟩

def BoundedAt (W : NormalWindow k₀ j) (both : Prop) (c : ℝ)
    (x : Model d) (w : Point (base).prestable.curve) : Prop :=
  ∀ a b, OffReading F R j he hY hZ m W x w a b → BoundedPair both c a b

local notation "J" => F.onIndex i
local notation "A" => R J j
local notation "L" => MarkedChartSpan.right (ComparisonChart.span (Landing.chart (F i)))
local notation "M" => MarkedChartSpan.left (Pair.span A)
local notation "B₁" => pullback.fst L M
local notation "o" => IsLocalRing.closedPoint ℂ

variable {z : Model e} (γ : Model e → Point
  (pullback (F i).chart.span.right (R (F.onIndex i) j).span.left))

theorem bound_branch (hW : Evaluation.Realizes D W)
    (hγ : letI := (A).affine
          letI := (P J).affine
          AnalyticPoints γ z)
    (hc : ∀ᶠ y in 𝓝 z, γ y ≫ B₁ = (F i).point y)
    (hq : ∀ᶠ y in 𝓝 z, γ y ≫ place F R i j = q y ≫ ρ)
    (hz : z ∈ (Q i).coordinates.domain) (hr' : F.regularPoint i z hz)
    (hp : q z ≫ σ = D.point x₀) {both : Prop}
    (hopen : both → (q z ≫ ρ) o ∈ System.windowOpen D) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ y in 𝓝 z, ∀ x : Model d, q y ≫ σ = D.point x →
      BoundedAt F R j he hY hZ m W both c x (q y ≫ ρ) := by
  let _ := D.open_map
  have hap : (q z ≫ σ) o ∈ apartLocus D.seed.terms := by
    rw [hp]
    exact seed_apart _ _ D.seed
  obtain ⟨φ, hφ, hk, h₀, _⟩ := FibreIntegral.Relative.scalar_cutoff 1
  obtain ⟨t', u', hu, hn, hr₁, _, c, hc₁, hb⟩ := fields F R i j D.p γ q m
    hγ hc hq hY hZ hz hr' D.seed.terms hap φ hφ hk h₀
  have ha := at_points F R i j D.p γ q m t' u' hu hn hr₁
  by_cases ho : both
  · obtain ⟨c', hc', hb'⟩ := window_bound F R i j D γ q m hγ hc hq hz
      t' u' hu hn hr₁.1.self_of_nhds (hopen ho)
    refine ⟨c', hc', ?_⟩
    filter_upwards [ha, hb'] with y hy hy' x hx a b hv
    obtain ⟨rfl, rfl⟩ := read_inner F R i j he hY hZ m D q t' u' hW hy hx hv
    exact ⟨Or.inl hy'.1.1, fun _ => ⟨hy'.1.1, hy'.2.1⟩⟩
  refine ⟨c, hc₁, ?_⟩
  filter_upwards [ha, hb] with y hy hy' x hx a b hv
  obtain ⟨rfl, rfl⟩ := read_inner F R i j he hY hZ m D q t' u' hW hy hx hv
  exact ⟨hy'.imp And.left And.left, fun h => (ho h).elim⟩

end Passage
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
