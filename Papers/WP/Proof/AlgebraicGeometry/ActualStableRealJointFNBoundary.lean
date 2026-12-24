import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNLocalBounds

/-! Compactness reduces all analytic estimates to local tests at nodal curves. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n


namespace Gauge

variable {hr} (G : Gauge hr) (L : Fin n → ℝ)

theorem of_near (w : Cutoff (domains hr))
    (h : ∀ p ∈ w.realSupport, G.Near L w.target p) :
    G.Controlled L w := by
  classical
  choose B hb hh using fun p : w.realSupport => h p p.2
  obtain ⟨t,ht⟩ := w.compactReal.elim_nhds_subcover' _ (fun x hx => hh ⟨x,hx⟩)
  refine ⟨∑ p ∈ t, B p,Finset.sum_nonneg fun p _ => hb p,?_⟩
  intro y hy
  obtain ⟨p,hp⟩ := mem_iUnion.mp (ht hy.1)
  obtain ⟨hp,hpy⟩ := mem_iUnion.mp hp
  obtain ⟨A,hA,h₁,h₂,h₃⟩ := hpy hy.2
  have he := Finset.single_le_sum (f := B) (fun p _ => hb p) hp
  exact ⟨A,hA,h₁.trans he,h₂.trans he,h₃.trans he⟩

theorem of_boundary (hd : 0 < d₀) (w : Cutoff (domains hr))
    (h : ∀ x ∈ smoothOpen hr w.target, 0 < liouville (G.limit L w.target x))
    (hb : ∀ p ∈ w.realSupport, p ∉ smoothOpen hr w.target → G.Near L w.target p) :
    G.Controlled L w := by
  apply G.of_near
  intro p hp
  by_cases he : p ∈ smoothOpen hr w.target
  · exact G.near_smooth L hd _ he (h p he)
  exact hb p hp he

end Gauge


variable {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : BorderedWP.ClassicalFNCoordinates D L)


variable {M : WPSource.GeometricMarkingGroup P}
  {C : BorderedWP.InversePrecompositionAction P L M}
  {ν : Measure (BorderedWP.Moduli P L)} (O : BorderedWP.OrbifoldMeasureCharts P F M C ν)


namespace Identification

variable (J : Identification g C) {m : ℕ} (W : (domains hr).FiniteCover m)
  (α : Fin m → RealModel (WP.dimension g n) → Alt (WP.dimension g n) 2)


theorem positive_at (h : J.InCoordinates hr F W α) (i : Fin m) {x : V}
    (hx : x ∈ smoothOpen hr (W.piece i).target) : 0 < liouville (α i x) := by
  obtain ⟨_,_,_,h'⟩ := h i x hx
  obtain ⟨_,_,hc,ha⟩ := (h' 1).self_of_nhds
  apply lt_of_le_of_ne ha
  intro hn
  have he := signed_jacobian hc ha
  rw [← hn,mul_zero] at he
  exact zero_ne_one he

include O in
theorem chart_of_boundary (hν : ν univ ≠ ⊤) (hd : 0 < d₀) (U : Gauge hr)
    (h : J.InCoordinates hr F W (U.profile W L))
    (hb : ∀ i, ∀ p ∈ (W.piece i).realSupport, p ∉ smoothOpen hr (W.piece i).target →
      U.Near L (W.piece i).target p) : ChartApproximation hr ν L :=
  J.chart_of_bounds hr F O W U hν h (fun i => U.of_boundary L hd _ (fun _ hx =>
    J.positive_at hr F W _ h i hx) (hb i))

end Identification
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
