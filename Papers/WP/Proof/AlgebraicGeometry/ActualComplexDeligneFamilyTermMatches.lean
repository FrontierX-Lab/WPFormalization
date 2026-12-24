import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFamilyTermArea

/-! Identifying the vertical curvature in a regular product chart. -/

noncomputable section
set_option autoImplicit false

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


namespace System

variable {j : Index Y}
local notation "base" => StableMarkedFamilyOver.family (P.family j)
local notation "X" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable base)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "Total" => Model d × ℂ
local notation "Place" => Point (X)
local notation "coords" => FramedChart.coordinates (P j)

open Moving Moving.FibreIntegral Moving.FibreIntegral.Relative
open Relative.Density

namespace FamilyTerm

variable {y : Model d} {T : System F (P.curve j y)} {R : P.Pairs}
    {hy : y ∈ (P j).coordinates.domain} {he : e = d + 1} {hY : chartAtlas Y} {hZ : chartAtlas Z}
    [Smooth (P.curve j y).prestable.projection]
    [∀ a, SmoothOfRelativeDimension d (Y a).ground]
    [∀ a, LocallyOfFiniteType (Z a).ground]
    {V : Q.Pairs} {m : Hermitian.Metric (line V 0)}
local notation "U" => familyCover T R hy he hY hZ
local notation "L" l => Patch.sheet (T.patch l) R hy he hY hZ

local notation "G" => regular_centre T R hy he hY hZ
local notation "P₁" l => RegularSlice.disk (G) l
local notation "τ" l => Disk.point (T.disk l)
local notation "p₀" => pullback.fst pr (LocalChart.point (coords) y)
local notation "i₀" l => Patch.i (T.patch l)
local notation "a₀" l => Patch.a (T.patch l)

theorem Valid.matches {B : FamilyTerm P j} (h : B.Valid y) {i : Index Z}
    (f : Total → Model e) (E : Passage.Excision F m)
    {A : Relative.Curvature (U)} (ha : T.Framed R hy he hY hZ m A)
    (g t : Relative.Field (U))
    (hc : ∀ z ∈ ball (0 : ℂ) B.radius, AnalyticAt ℂ f (y, z) ∧
      f (y, z) ∈ (Q i).coordinates.domain ∧ B.weight (y, z) = E.weight i (f (y, z)) ∧
      B.omega (y, z) = readMetric m i f (y, z) (ver _ 1) (ver _ Complex.I) ∧
      ∀ l u, u ∈ closedBall (0 : ℂ) (T.disk l).r →
        B.bump.chart (y, z) = (τ l) u ≫ p₀ →
        Nonempty (Q.curve i (f (y, z)) ⟶ Q.curve (i₀ l) ((a₀ l) u)) ∧
        (u ≠ 0 → B.first (y, z) = g.val l (y, u) ∧ B.second (y, z) = t.val l (y, u))) :
    h.Matches (G) ((Display.full g A t).slice y)
      (fun l z => E.weight (i₀ l) ((a₀ l) z)) := by
  intro l z hz
  let δ := h.disk.change (P₁ l)
  have hn (w) (hw : w ∈ δ.source) := by
    obtain ⟨ht, hv⟩ := h.disk.moves (P₁ l) hw
    have ht' := ball_subset_closedBall (ball_subset_ball (T.disk l).small_lt.le ht)
    have hu := hc w (ball_subset_ball (B.pad.rIn_lt_rOut.trans B.larger).le hw.1)
    have heq := hv.trans (RegularSlice.centre_point (R := R) (he := he) (hY := hY)
      (hZ := hZ) hy T l ht)
    exact And.intro ht' (hu.2.2.2.2 l _ ht' heq)
  have hδ : AnalyticAt ℂ δ z := (h.disk.holomorphic (P₁ l) hz).1
  have hz' := hc z (ball_subset_ball (B.pad.rIn_lt_rOut.trans B.larger).le hz.1)
  have hh := (δ.open_source.eventually_mem hz).mono hn
  have hi := hh.self_of_nhds
  have heq : ∀ᶠ w in 𝓝 z, Nonempty
      (Q.curve i (f (y, w)) ⟶ Q.curve (i₀ l) ((L l) (y, δ w))) := by
    filter_upwards [hh] with w hw
    rw [(T.patch l).sheet_at R hy he hY hZ (z := δ w) hw.1]
    exact hw.2.1
  have h₁ := punctured_germ δ hz (restrict y B.first) (restrict y (g.val l))
    (B.hf.continuous.comp (continuous_const.prodMk continuous_id))
    ((g.smooth l).continuous.comp (continuous_const.prodMk continuous_id))
    (hh.mono fun _ hw h' => (hw.2.2 h').1)
  have h₂ := punctured_germ δ hz (restrict y B.second) (restrict y (t.val l))
    (B.hs.continuous.comp (continuous_const.prodMk continuous_id))
    ((t.smooth l).continuous.comp (continuous_const.prodMk continuous_id))
    (hh.mono fun _ hw h' => (hw.2.2 h').2)
  refine ⟨h₁.eq_of_nhds, h₂.eq_of_nhds, hz'.2.2.2.1.trans
    (read_area ha hz'.1 hz'.2.1 hδ hi.1 heq), hz'.2.2.1.trans ?_⟩
  exact E.invariant i (i₀ l) _ _ hz'.2.1 ((T.patch l).lands _) hi.2.1.some

end FamilyTerm
end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
