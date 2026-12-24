import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFamilyBumpPartition

/-! A finite choice of total-space bumps covers all comparison branches near a chart pair. -/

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

local notation "J" => F.onIndex i
local notation "A" => R J j
local notation "L" => MarkedChartSpan.right (ComparisonChart.span (Landing.chart (F i)))
local notation "M" => MarkedChartSpan.left (Pair.span A)
local notation "B₁" => pullback.fst L M
local notation "V₁" => pullback.snd L M
local notation "N" => MarkedChartSpan.right (Pair.span A)
local notation "o" => IsLocalRing.closedPoint ℂ

variable {α : Type} (D : α → FamilyBump P j)

theorem cover_chart {y : Model e} (hy : y ∈ (Q i).coordinates.domain)
    (hx : x ∈ (P j).coordinates.domain)
    (ho : ∀ a : Point (pullback L M), a ≫ B₁ = (F i).point y →
      a ≫ V₁ ≫ N = (P j).coordinates.point x →
      ∃ (r : α) (q : Model d × ℂ), a ≫ place F R i j = (D r).chart q ∧
        ∀ᶠ t in 𝓝 q, (D r).val t = 1) :
    ∃ s : Finset α, ∀ᶠ z : Model e × Model d in 𝓝 (y, x),
      ∀ w : Point (pullback L M), w ≫ B₁ = (F i).point z.1 →
        w ≫ V₁ ≫ N = (P j).coordinates.point z.2 →
        ∃ r ∈ s, (D r).ext (w ≫ place F R i j) = 1 := by
  classical
  let _ := (P J).affine
  let _ := (A).affine
  by_contra hn
  have hbad (n : Finset α × ℕ) : ∃ (z : Model e × Model d) (w : Point (pullback L M)),
      dist z (y, x) < 1 / ((n.2 : ℝ) + 1) ∧ w ≫ B₁ = (F i).point z.1 ∧
      w ≫ V₁ ≫ N = (P j).coordinates.point z.2 ∧
      ¬ ∃ r ∈ n.1, (D r).ext (w ≫ place F R i j) = 1 := by
    by_contra! hn'
    refine hn ⟨n.1, ?_⟩
    filter_upwards [ball_mem_nhds (y, x) (show 0 < 1 / ((n.2 : ℝ) + 1) by positivity)]
      with z hz w hb hc
    exact hn' z w (mem_ball.mp hz) hb hc
  choose u w hu using hbad
  let l := Ultrafilter.of (atTop : Filter (Finset α × ℕ))
  have hn₁ : Tendsto (fun n : Finset α × ℕ => n.2) atTop atTop := by
    apply Filter.tendsto_atTop.mpr
    intro m
    exact (eventually_ge_atTop ((∅ : Finset α), m)).mono fun _ h => h.2
  have ht : Tendsto u atTop (𝓝 (y, x)) :=
    Metric.tendsto_nhds.mpr fun _ hr₁ =>
      ((tendsto_one_div_add_atTop_nhds_zero_nat.comp hn₁).eventually
        (gt_mem_nhds hr₁)).mono fun n hn' => (hu n).1.trans hn'
  have hl : Tendsto u l (𝓝 (y, x)) := ht.mono_left (Ultrafilter.of_le _)
  obtain ⟨a, ha, hb, hc⟩ := limit F R i j hy hx hl.fst_nhds hl.snd_nhds w
    (Eventually.of_forall fun n => ⟨(hu n).2.1, (hu n).2.2.1⟩)
  obtain ⟨r, q, he', hq⟩ := ho a hb hc
  have hq' : q ∈ tsupport (D r).val :=
    subset_tsupport _ (show (D r).val q ≠ 0 by rw [hq.self_of_nhds]; exact one_ne_zero)
  have hg := (D r).germ q hq'
  have hgr : ∀ᶠ n in (l : Filter (Finset α × ℕ)),
      (w n ≫ place F R i j) ≫ π ≫ (P.family j).ground = 𝟙 _ := by
    filter_upwards [hl.snd_nhds.eventually ((P j).coordinates.isOpen.eventually_mem hx)]
      with n hn'
    rw [← Category.assoc, Category.assoc (w n), place_base, (hu n).2.2.1]
    exact (P j).coordinates.ground_eq hn'
  obtain ⟨hr₁, hr₂⟩ := hg.recovers_limit (place F R i j) ha he' hgr
  have hs : ∀ᶠ n in (l : Filter (Finset α × ℕ)), ({r} : Finset α) ≤ n.1 :=
    ((eventually_ge_atTop (({r} : Finset α), (0 : ℕ))).mono fun _ h => h.1).filter_mono
      (Ultrafilter.of_le _)
  obtain ⟨n, h₁, h₂, h₃⟩ := (hs.and (hr₂.and (hr₁.eventually hq))).exists
  refine (hu n).2.2.2 ⟨r, h₁ (Finset.mem_singleton_self _), ?_⟩
  rw [FamilyBump.ext, ite_eq_left h₂, h₃]

end Passage
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
