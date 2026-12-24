import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodyUnmarked
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinNodeCoordinates

/-! Limits of analytic disks on stable marked families. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody

local notation:max "pt " K:max => Spec (CommRingCat.of K)
local notation "k₀" => Spec (CommRingCat.of ℂ)
variable {X : Scheme.{0}} {g n : ℕ}

open Filter _root_.Topology

variable {Y W : Scheme.{0}} {a : ℂ → Point X}
local notation "o" => IsLocalRing.closedPoint ℂ
open Sheet Metric
variable {I : Type} {L : Filter I} {F : I → ℂ → Point X} {P : Point X → Prop}
    {z : ℂ}

variable (C : StableMarkedCurveFamily Y g n)
local notation "π₀" => C.prestable.projection
local notation "T₀" => C.prestable.curve
local notation "σ₀" => C.prestable.marks


variable {D : I → ℂ → Point C.prestable.curve} {u : ℂ → Point C.prestable.curve}
    [L.NeBot] (h : Approaches (Ordinary C) D L u) {v : Point Y}
    (hv : ∀ w, u w ≫ C.prestable.projection = v)
include h hv

attribute [local instance] PointedPrestableFamily.proper PointedPrestableFamily.lfp

theorem smooth_limit [IsAffine Y] [IsLocallyNoetherian Y] (z : ℂ) :
    u z (o) ∈ (π₀).smoothLocus := by
  by_contra hn
  obtain ⟨W,hW,r,hr,x,hx⟩ := through (u z)
  have hn' : r (x (o)) ∉ (π₀).smoothLocus := by
    change (x ≫ r) (o) ∉ _
    rw [hx]
    exact hn
  obtain ⟨X,Y,hX,hY,hc⟩ := node_coordinates C r x hn'
  obtain ⟨b,hb,he⟩ := (h.analytic z).lift r hx
  have hx' : x = b z := (cancel_mono r).mp (hx.trans he.self_of_nhds.symm)
  subst x
  have hX' : ∀ᶠ w in 𝓝 z, X (b w) = 0 := by
    apply h.omit r b he X hX
    filter_upwards [hc] with y hy
    refine ⟨hy.1,fun d w hw hd => (hy.2.2.1 d w hw hd).1,fun hm => ?_⟩
    exact (hy.2.2.2.1 (by rw [← Category.assoc]; exact hm.1)).1
  have hY' : ∀ᶠ w in 𝓝 z, Y (b w) = 0 := by
    apply h.omit r b he Y hY
    filter_upwards [hc] with y hy
    refine ⟨hy.2.1,fun d w hw hd => (hy.2.2.1 d w hw hd).2,fun hm => ?_⟩
    exact (hy.2.2.2.1 (by rw [← Category.assoc]; exact hm.1)).2
  have hb' : Tendsto b (𝓝 z) (around (b z)) := tendsto_around.mpr fun t =>
    (hb.self_of_nhds t).continuousAt
  apply no_constant_germ h.analytic h.varies (p := u z) (x := z)
  filter_upwards [hb'.eventually hc,hX',hY',he] with w hw hx₁ hy₁ hw'
  have hbw := hw.2.2.2.2 (by rw [← Category.assoc,← Category.assoc,hw',hx,hv,hv]) hx₁ hy₁
  rw [← hw',hbw,hx]

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody
