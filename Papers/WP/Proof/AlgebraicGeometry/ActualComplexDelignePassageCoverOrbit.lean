import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePassageCoverChart

/-! Finite covers by total-space charts over compact sets of regular upper orbits. -/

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

def Covered (s : Finset α) (v : Q.Orbits) (y : Model d) : Prop :=
  ∀ (l : Index Z) (w : Model e) (hw : w ∈ (Q l).coordinates.domain),
    Q.orbit ⟨l, w, hw⟩ = v → ∀ a : P.curve (F.onIndex l) (F.onChart l w) ⟶ P.curve j y,
      ∃ r ∈ s, (D r).ext ((F.fixed l hw a).point ≫
        pullback.fst π ((P j).coordinates.point y)) = 1

theorem cover_orbit {y : Model e} (hy : y ∈ (Q i).coordinates.domain)
    (hx : x ∈ (P j).coordinates.domain) (S : Q.Pairs)
    (ho : ∀ a : Point (pullback L M), a ≫ B₁ = (F i).point y →
      a ≫ V₁ ≫ N = (P j).coordinates.point x →
      ∃ (r : α) (q : Model d × ℂ), a ≫ place F R i j = (D r).chart q ∧
        ∀ᶠ t in 𝓝 q, (D r).val t = 1) :
    ∃ s : Finset α, ∀ᶠ z : Q.Orbits × Model d in 𝓝 (Q.orbit ⟨i, y, hy⟩, x),
      Covered F j D s z.1 z.2 := by
  obtain ⟨s, hb⟩ := cover_chart F R i j D hy hx ho
  obtain ⟨U, hU, T, hT, h⟩ := mem_nhds_prod_iff.mp hb
  have hu := Projection.orbit_window i S hy hU
  have ht := inter_mem hT ((P j).coordinates.isOpen.mem_nhds hx)
  let p := (Q.orbit ⟨i, y, hy⟩, x)
  refine ⟨s, ?_⟩
  filter_upwards [(continuous_fst.tendsto p).eventually hu,
    (continuous_snd.tendsto p).eventually (eventually_mem_set.mpr ht)] with z hz hz'
  obtain ⟨u, hu', h₀, he'⟩ := hz
  intro l w ha hl b
  obtain ⟨a⟩ := (Q.orbit_eq ⟨l, w, ha⟩ ⟨i, u, h₀⟩).mp (hl.trans he'.symm)
  obtain ⟨d', hd⟩ := F.fixed_transfer i h₀ ha a.symm b
  obtain ⟨t', h₁, h₂, h₃⟩ := represent F R i j h₀ hz'.2 d'
  rw [← hd, ← h₃]
  exact h (a := (u, z.2)) ⟨hu', hz'.1⟩ t' h₁ h₂

theorem cover_compact {K : Set Q.Orbits} (hK : IsCompact K)
    (h : ∀ u ∈ K, ∃ s : Finset α, ∀ᶠ z : Q.Orbits × Model d in 𝓝 (u, x),
      Covered F j D s z.1 z.2) :
    ∃ s : Finset α, ∀ᶠ y in 𝓝 x, ∀ u ∈ K, Covered F j D s u y := by
  classical
  let O := fun s : Finset α => interior {z : Q.Orbits × Model d | Covered F j D s z.1 z.2}
  have h₁ : K ×ˢ ({x} : Set (Model d)) ⊆ ⋃ s, O s := by
    rintro ⟨u, y⟩ ⟨hu, hy⟩
    change y = x at hy
    subst y
    obtain ⟨s, hs⟩ := h u hu
    exact Set.mem_iUnion.mpr ⟨s, mem_interior_iff_mem_nhds.mpr hs⟩
  obtain ⟨t, ht⟩ := (hK.prod isCompact_singleton).elim_finite_subcover O
    (fun _ => isOpen_interior) h₁
  obtain ⟨U, T, _, hT, h₃, h₄, h₅⟩ :=
    generalized_tube_lemma hK isCompact_singleton (isOpen_biUnion fun _ _ => isOpen_interior) ht
  refine ⟨t.biUnion id, ?_⟩
  filter_upwards [hT.eventually_mem (h₄ (Set.mem_singleton x))] with y hy u hu
  obtain ⟨s, hs, h₆⟩ := Set.mem_iUnion₂.mp (h₅ (a := (u, y)) ⟨h₃ hu, hy⟩)
  have hc : Covered F j D s u y := interior_subset (s := {z : Q.Orbits × Model d |
    Covered F j D s z.1 z.2}) (a := (u, y)) h₆
  intro l w hw hl a
  obtain ⟨r, hr₁, hr₂⟩ := hc l w hw hl a
  exact ⟨r, Finset.mem_biUnion.mpr ⟨s, hs, hr₁⟩, hr₂⟩

end Passage
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
