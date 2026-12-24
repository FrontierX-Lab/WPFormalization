import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointExchangeLimit
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointExchangeClipped
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBoundaryHeight

/-! Exchange the original and the permuted physical densities on the measured drop cover. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Pieces Forget Forget.Descent WP.External.TopPairing
open Collision (stable_succ)
open Physical OpenSmoothChartArrows MeasureTheory WP.External
open Physical.SmoothCurves Physical.Boundary Weak
open Sparse

namespace Drop.MeasuredCut

attribute [local instance] finiteType
variable {g n : ℕ} (hr : 2 < 2 * g + n)

local notation "S₀" => arrows hr
local notation "Y₀" => realDiagram S₀
local notation "V₀" => cover hr
local notation "d₀" => WP.dimension g (n + 1)
local notation "hr₁" => stable_succ hr
local notation "J₀" => Index (families hr₁)
local notation "W₁" => FiniteCover.tracePartition S₀ V₀
local notation "V" => RealModel d₀
local notation "b₀" => Fin (Exists.choose (finite hr))
local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)
local notation "W₂" => heightWeight (hr := hr)

theorem density_exchange (τ : Equiv.Perm (Fin (n + 1))) {F F' : J₀ → V → ℝ}
    (hc : ∀ i, ∀ y ∈ interior hr i, ContinuousAt (F i) y)
    (hc' : ∀ i, ∀ y ∈ interior hr i, ContinuousAt (F' i) y)
    (hi : ∀ l, Integrable fun y => ((V₀).normalized S₀ l).realWeight y * F (i₀ l) y)
    (hi' : ∀ l, Integrable fun y => ((V₀).normalized S₀ l).realWeight y * F' (i₀ l) y)
    (hF : DensityCompatible hr F) (hF' : DensityCompatible hr F')
    (h : DensityRelabel hr τ F F') :
    (∑ l, ∫ y, ((V₀).normalized S₀ l).realWeight y * F (i₀ l) y) =
      ∑ l, ∫ y, ((V₀).normalized S₀ l).realWeight y * F' (i₀ l) y := by
  obtain ⟨H,_⟩ := Physical.Boundary.height_potential hr₁ (fullCover hr)
  have hb (R : ℝ) (i : J₀) (x : V) (hx : x ∈ interior hr i) :
      exchangeCutoff (hr := hr) H R i x ∈ Set.Icc (0 : ℝ) 1 := by
    rw [exchangeCutoff, Set.indicator_of_mem hx]
    exact height_bound H R i x
  have he (i : J₀) (x : V) (hx : x ∈ interior hr i) :
      ∀ᶠ R in atTop, exchangeCutoff (hr := hr) H R i x = 1 := by
    filter_upwards [height_one (hr := hr) H i x] with R hR
    rw [exchangeCutoff, Set.indicator_of_mem hx, hR]
  have h₀ := exchange_mask_limit (hr := hr) F' hi' (exchangeCutoff (hr := hr) H)
    (fun R hR _ _ hx => exchange_cutoff_continuous H R hR hx.1) hb he
  have h₁ := exchange_mask_limit (hr := hr) F hi (fun R => relabelCutoff (hr := hr) H R τ)
    (fun R hR _ _ hx => relabel_cutoff_continuous H R τ hR hx.1)
    (by
      intro R i x hx
      obtain ⟨j,φ,hφ⟩ := pair_path τ hx.1
      have hp := hφ.self_of_nhds
      rw [relabel_cutoff_rel H R τ hx.1 hp.2.1 hp.2.2.2.2.self_of_nhds]
      exact hb R j _ (pair_interior hp hx))
    (by
      intro i x hx
      obtain ⟨j,φ,hφ⟩ := pair_path τ hx.1
      have hp := hφ.self_of_nhds
      filter_upwards [he j _ (pair_interior hp hx)] with R hR
      rw [relabel_cutoff_rel H R τ hx.1 hp.2.1 hp.2.2.2.2.self_of_nhds,hR])
  refine tendsto_nhds_unique (h₁.congr' ?_) h₀
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact clipped_exchange τ H R hR hc hc' hF hF' h

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
