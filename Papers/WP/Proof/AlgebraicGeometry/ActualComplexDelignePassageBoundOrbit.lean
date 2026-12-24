import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePassageBoundChart
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointExciseBound
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointExciseTube

/-! The noncentral bound is independent of the chosen representative of an upper orbit. -/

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

variable {B : Type} [CommRing B] (D : Symbol.Germ B (k₀ j) (P j).coordinates x)
local notation "J" => F.onIndex i
local notation "A" => R J j
local notation "L" => MarkedChartSpan.right (ComparisonChart.span (Landing.chart (F i)))
local notation "M" => MarkedChartSpan.left (Pair.span A)
local notation "B₁" => pullback.fst L M
local notation "V₁" => pullback.snd L M
local notation "N" => MarkedChartSpan.right (Pair.span A)
local notation "o" => IsLocalRing.closedPoint ℂ

theorem OrbitBound.mono {both : Prop} {c c' : ℝ} {v : Q.Orbits}
    (h : OrbitBound F R j he hY hZ m W both c v x) (hc : c ≤ c') :
    OrbitBound F R j he hY hZ m W both c' v x :=
  fun l y hy hl a => BoundedAt.mono F R j he hY hZ m (h l y hy hl a) hc

theorem bound_orbit {y : Model e} (hy : y ∈ (Q i).coordinates.domain)
    (hr' : F.regularPoint i y hy)
    (hx : x ∈ (P j).coordinates.domain) (hW : Evaluation.Realizes D W) (hw : x ∈ W.domain)
    {both : Prop} (ho : both → SafeAt F j m W (Q.orbit ⟨i, y, hy⟩) x) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ z : Q.Orbits × Model d in 𝓝 (Q.orbit ⟨i, y, hy⟩, x),
      OrbitBound F R j he hY hZ m W both c z.1 z.2 := by
  obtain ⟨c, hc, hb⟩ := bound_chart F R i j he hY hZ m D hy hr' hx hW hw (both := both)
    (by
      intro h w h₁ h₂
      obtain ⟨a, ha⟩ := evaluate F R i j hy h₁ h₂
      rw [← ha, System.window_iff D hr hW hx hw (F.fixed i hy a).section_eq]
      exact (ho h i y hy rfl).2 hw a)
  obtain ⟨U, hU, T, hT, h⟩ := mem_nhds_prod_iff.mp hb
  have hu := Projection.orbit_window i V hy hU
  have ht := inter_mem hT ((P j).coordinates.isOpen.mem_nhds hx)
  let p := (Q.orbit ⟨i, y, hy⟩, x)
  refine ⟨c, hc, ?_⟩
  filter_upwards [(continuous_fst.tendsto p).eventually hu,
    (continuous_snd.tendsto p).eventually (eventually_mem_set.mpr ht)] with z hz hz'
  obtain ⟨u, hu', h₀, he'⟩ := hz
  intro l w ha hl b
  obtain ⟨a⟩ := (Q.orbit_eq ⟨l, w, ha⟩ ⟨i, u, h₀⟩).mp (hl.trans he'.symm)
  obtain ⟨d', hd⟩ := F.fixed_transfer i h₀ ha a.symm b
  obtain ⟨t', h₁, h₂, h₃⟩ := represent F R i j h₀ hz'.2 d'
  rw [← hd, ← h₃]
  exact h (a := (u, z.2)) ⟨hu', hz'.1⟩ t' h₁ h₂

end Passage
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
