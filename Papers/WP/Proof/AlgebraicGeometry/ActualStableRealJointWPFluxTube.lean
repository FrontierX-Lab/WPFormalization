import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFluxCutoff
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFluxEnergy

/-! The gauge height produces an exhaustion with locally bounded gradient energy. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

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

open Pieces.Moving Pieces.Moving.FibreIntegral SmoothCurves
open scoped Real
namespace Boundary

variable {hr} (G : Gauge hr) (i : Index (families hr))
  {χ : RealModel (WP.dimension g n) → ℝ} {x : RealModel (WP.dimension g n)}

theorem plateau {p : V} {U : Set V} (hu : U ∈ 𝓝 p) :
    ∃ χ : V → ℝ, tsupport χ ⊆ U ∧ HasCompactSupport χ ∧ ContDiff ℝ ∞ χ ∧
      (∀ x, ‖χ x‖ ≤ 1) ∧ ∀ᶠ x in 𝓝 p, χ x = 1 := by
  obtain ⟨b, hb, hk, hd, _, h⟩ := exists_contDiff_tsupport_subset (n := ⊤) hu
  let χ (x : V) := Real.smoothTransition (2 * b x)
  have hs : tsupport χ ⊆ tsupport b := by
    apply closure_mono
    intro x hx he
    change b x = 0 at he
    exact hx (Real.smoothTransition.zero_of_nonpos (by rw [he, mul_zero]))
  refine ⟨χ, hs.trans hb, IsCompact.of_isClosed_subset hk (isClosed_tsupport χ) hs,
    Real.smoothTransition.contDiff.comp (contDiff_const.mul hd), ?_, ?_⟩
  · intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  filter_upwards [hd.continuous.continuousAt.eventually
    (lt_mem_nhds (show 1 / 2 < b p by rw [h]; norm_num))] with x hx
  change 1 / 2 < b x at hx
  exact Real.smoothTransition.one_of_one_le (by linarith)

theorem flux_tube {p : V} (hp : p ∈ (charts hr).C.chart i) {f : V → ℝ}
    (hf : ∀ x ∈ smoothOpen hr i, ContDiffAt ℝ ∞ f x)
    (hb : ∃ B : ℝ, ∀ᶠ x in 𝓝 p, x ∈ smoothOpen hr i → ‖f x‖ ≤ B)
    (he : ∃ U : Set V, IsOpen U ∧ p ∈ U ∧ IntegrableOn
      (fun x => ‖fderiv ℝ (G.height i) x‖ ^ 2) (U ∩ smoothOpen hr i)) :
    ∃ A : Set V, IsOpen A ∧ p ∈ A ∧ ∀ u v : V,
      (∀ x ∈ smoothOpen hr i, dir u (dir u f) x + dir v (dir v f) x ≤ 0) →
      IntegrableOn (burden f u v) (A ∩ smoothOpen hr i) := by
  obtain ⟨U, ho, hu, hi⟩ := he
  obtain ⟨B, hb⟩ := hb
  obtain ⟨S, hs, hs', hS⟩ := mem_nhds_iff.mp
    (((ho.eventually_mem hu).and (((charts hr).C.chartOpen i).eventually_mem hp)).and hb)
  obtain ⟨χ, hχ, hk, hd, hn, hc⟩ := plateau (g := g) (n := n) (hs'.mem_nhds hS)
  have hU : tsupport χ ⊆ U := fun _ hx => (hs (hχ hx)).1.1
  have hV : tsupport χ ⊆ (charts hr).C.chart i := fun _ hx => (hs (hχ hx)).1.2
  obtain ⟨A, ha, ha', hA⟩ := mem_nhds_iff.mp ((hs'.eventually_mem hS).and hc)
  obtain ⟨C, _, hC⟩ := Gauge.transition_bound
  let t := tsupport χ ∩ smoothOpen hr i
  have ht : MeasurableSet t :=
    (isClosed_tsupport χ).measurableSet.inter (smooth_open hr i).measurableSet
  let R (x : V) := 2 * ‖fderiv ℝ χ x‖ ^ 2 + 2 * C ^ 2 * ‖fderiv ℝ (G.height i) x‖ ^ 2
  have hR : Integrable (t.indicator R) := by
    rw [integrable_indicator_iff ht]
    have ha : IntegrableOn (fun x => ‖fderiv ℝ χ x‖ ^ 2) t :=
      ((hd.continuous_fderiv (by simp)).norm.pow 2).continuousOn.integrableOn_compact
        (show IsCompact (tsupport χ) from hk) |>.mono_set inter_subset_left
    have hq := hi.mono_set (show t ⊆ U ∩ smoothOpen hr i from fun _ hx => ⟨hU hx.1, hx.2⟩)
    exact (ha.const_mul 2).add (hq.const_mul (2 * C ^ 2))
  refine ⟨A, ha', hA, ?_⟩
  intro u v h
  have hv (j : ℕ) : tsupport (cutoff G i χ j) ⊆ t :=
    subset_inter (cutoff_support G i j) (cutoff_region G i hV j)
  refine integrable_burden (s := S ∩ smoothOpen hr i)
    (ha'.inter (smooth_open hr i)).measurableSet (fun _ hx => ⟨(ha hx.1).1, hx.2⟩)
    (fun x hx => hf x hx.2) (fun _ hx => (hs hx.1).2 hx.2)
    (cutoff G i χ) (cutoff_smooth G i hV hd)
    (fun j => IsCompact.of_isClosed_subset hk (isClosed_tsupport _) (cutoff_support G i j))
    (fun j _ hx => ⟨hχ (hv j hx).1, (hv j hx).2⟩)
    (fun _ hx => cutoff_limit G i hx.2 (ha hx.1).2) hR
    (fun _ => indicator_nonneg (fun _ _ => by unfold R; positivity) _) ?_ u v (fun x hx => h x hx.2)
  intro j x hx
  rw [indicator_of_mem (hv j hx)]
  exact cutoff_estimate G i hd (hn x) hC j (hv j hx).2

end Boundary
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
