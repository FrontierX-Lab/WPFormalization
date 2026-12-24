import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePassageBoundBranch

/-! Uniformity over all comparison branches through nearby pairs of points. -/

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

theorem BoundedAt.mono {both : Prop} {c c' : ℝ} {t : Point (base).prestable.curve}
    (h : BoundedAt F R j he hY hZ m W both c x t) (hc : c ≤ c') :
    BoundedAt F R j he hY hZ m W both c' x t :=
  fun a b h' => (h a b h').mono hc

theorem bound_chart {y : Model e} (hy : y ∈ (Q i).coordinates.domain)
    (hr' : F.regularPoint i y hy)
    (hx : x ∈ (P j).coordinates.domain) (hW : Evaluation.Realizes D W) (hw : x ∈ W.domain)
    {both : Prop}
    (ho : both → ∀ w : Point (pullback L M), w ≫ B₁ = (F i).point y →
      w ≫ V₁ ≫ N = (P j).coordinates.point x → (w ≫ place F R i j) o ∈ System.windowOpen D) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ z : Model e × Model d in 𝓝 (y, x),
      ∀ w : Point (pullback L M), w ≫ B₁ = (F i).point z.1 →
        w ≫ V₁ ≫ N = (P j).coordinates.point z.2 →
        BoundedAt F R j he hY hZ m W both c z.2 (w ≫ place F R i j) := by
  classical
  let _ := (P J).affine
  let _ := (A).affine
  let _ := D.open_map
  by_contra hn
  have hbad (n : ℕ) : ∃ (z : Model e × Model d) (w : Point (pullback L M)),
      dist z (y, x) < 1 / ((n : ℝ) + 1) ∧ w ≫ B₁ = (F i).point z.1 ∧
      w ≫ V₁ ≫ N = (P j).coordinates.point z.2 ∧
      ¬ BoundedAt F R j he hY hZ m W both (n + 1) z.2 (w ≫ place F R i j) := by
    by_contra! hn'
    refine hn ⟨(n : ℝ) + 1, by positivity, ?_⟩
    filter_upwards [ball_mem_nhds (y, x) (show 0 < 1 / ((n : ℝ) + 1) by positivity)]
      with z hz w hb hc
    exact hn' z w (mem_ball.mp hz) hb hc
  choose u w hu using hbad
  let l := Ultrafilter.of (atTop : Filter ℕ)
  have ht : Tendsto u atTop (𝓝 (y, x)) :=
    Metric.tendsto_nhds.mpr fun _ hr₁ =>
      (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hr₁)).mono
        fun n hn' => (hu n).1.trans hn'
  have hl : Tendsto u l (𝓝 (y, x)) := ht.mono_left (Ultrafilter.of_le _)
  obtain ⟨a, ha, hb, hc⟩ := limit F R i j hy hx hl.fst_nhds hl.snd_nhds w
    (Eventually.of_forall fun n => ⟨(hu n).2.1, (hu n).2.2.1⟩)
  obtain ⟨γ, q, hγ, hq⟩ := local_route F R i j D.p hy hb hc (hW.projects x hw)
  have hh := hq.self_of_nhds
  rw [hγ.at_center] at hh
  have hp := along_route F R i j D.p hc hh (hW.projects x hw)
  obtain ⟨c, _, hbound⟩ := bound_branch F R i j he hY hZ m D q γ hW hγ.analytic
    hγ.projects hq hy hr' hp (both := both) (fun h => by rw [← hh]; exact ho h a hb hc)
  have hsame := hγ.unique hl.fst_nhds ha (Eventually.of_forall fun n => (hu n).2.1)
  have hce : ∀ᶠ n : ℕ in (l : Filter ℕ), c ≤ (n : ℝ) + 1 :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop c)).filter_mono (Ultrafilter.of_le _) |>.mono
        fun _ h => h.trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨n, ⟨he', hce'⟩, hq', hbound'⟩ := ((hsame.and hce).and
    (hl.fst_nhds.eventually (hq.and hbound))).exists
  rw [← he'] at hq'
  apply (hu n).2.2.2
  have hw' : (u n).2 ∈ W.domain := by
    by_contra h
    apply (hu n).2.2.2
    rintro a' b' ⟨_, hw'', _⟩
    exact (h hw'').elim
  have hh' := along_route F R i j D.p (hu n).2.2.1 hq' (hW.projects _ hw')
  rw [hq']
  exact BoundedAt.mono F R j he hY hZ m (hbound' _ hh') hce'

end Passage
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
