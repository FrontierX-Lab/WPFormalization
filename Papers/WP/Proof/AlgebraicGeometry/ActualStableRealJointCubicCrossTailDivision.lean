import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCrossTailSingular

/-! Along a forgetful fibre the differential of the other collision is analytically divisible. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.JointCap

open WP.Geometry.Prestable WP.Geometry.Cohomology ComplexEtale Pieces StableMarkedFamilyOver
open Forget Clutch.Contract Forget.Tail Filter
open scoped _root_.Topology ContDiff

local notation "K" => Spec (CommRingCat.of ℂ)
local notation "o" => IsLocalRing.closedPoint ℂ
variable {g n : ℕ}

open Drop
open Collision (stable_succ)
attribute [local instance] finiteType
variable (hr : 2 < 2 * g + n)
local notation "h₁" => stable_succ hr
local notation "h₂" => stable_succ h₁
local notation "d₁" => WP.dimension g (n + 1)
local notation "d₂" => WP.dimension g (n + 2)
local notation "J₁" => Index (families h₁)
local notation "J₂" => Index (families h₂)
local notation "V₁" => RealModel d₁
local notation "V₂" => RealModel d₂
local notation "W" => Model d₂
local notation "c₁" => complexify d₁
local notation "c₂" => complexify d₂
local notation "Q₂" => source h₁
local notation "Y₂" => realDiagram (arrows h₁)
local notation "F" => Drop.forget h₁
local notation "U" i:max => LocalChart.domain (FramedChart.coordinates (Q₂ i))
local notation "τ" => swapFresh n
variable {i j : Index (families (stable_succ (stable_succ hr)))}

open Forget.Fibre

set_option maxHeartbeats 1350000 in
-- Apply the analytic rank argument on both charts and divide in a transverse coordinate.
theorem tail_division {x : W} {f : W → W} (hx : x ∈ U i) (hf : AnalyticAt ℂ f x)
    (hj : f x ∈ U j) (hs : Function.Surjective (fderiv ℂ f x))
    (he : ∀ᶠ y in 𝓝 x, Nonempty (relabelStableFamily ((Q₂).curve i y) τ ⟶ (Q₂).curve j (f y)))
    (t u : Fin n) (hz : (F).density i t.succ x = 0) :
    let r := (F).density j u.succ ∘ f
    ∃ L : W → ℂ, AnalyticAt ℂ L x ∧ ∀ᶠ y in 𝓝 x, ∀ v : W,
      fderiv ℂ ((F).onChart i) y v = 0 →
      fderiv ℂ r y v = r y * (fderiv ℂ ((F).density i t.succ) y v * L y) := by
  intro r
  have hx₀ : (sectionAt h₁ t.succ).coord i ((c₂).symm x) = 0 := by
    change (F).density i t.succ ((c₂) ((c₂).symm x)) = 0
    rwa [ContinuousLinearEquiv.apply_symm_apply]
  obtain ⟨Y,hY,hv⟩ := spin_frame_all h₁ i hx t.succ hx₀
  have hr₀ := ((F).analytic_density j u.succ (f x) hj)
  have hr' : AnalyticAt ℂ r x := hr₀.comp hf
  let g' := fun y => fderiv ℂ r y (Y y)
  have hg : AnalyticAt ℂ g' x :=
    ((ContinuousLinearMap.id ℂ (W →L[ℂ] ℂ)).analyticAt_bilinear _).comp (hr'.fderiv.prod hY)
  have hd : ∃ L : W → ℂ, AnalyticAt ℂ L x ∧ ∀ᶠ y in 𝓝 x, g' y = r y * L y := by
    by_cases hrz : r x = 0
    · have hu : (sectionAt h₁ u.succ).coord j ((c₂).symm (f x)) = 0 := by
        change (F).density j u.succ ((c₂) ((c₂).symm (f x))) = 0
        rw [ContinuousLinearEquiv.apply_symm_apply]
        exact hrz
      obtain ⟨w,_,hw⟩ := (spin_collision_rank h₁ j hj u.succ hu).2
      have hn : fderiv ℂ r x ≠ 0 := by
        obtain ⟨v,hv⟩ := hs w
        intro h
        apply hw
        rw [← hv]
        have h₀ := DFunLike.congr_fun h v
        unfold r at h₀
        rw [fderiv_comp x hr₀.differentiableAt hf.differentiableAt] at h₀
        exact h₀
      obtain ⟨hF,v,hv',hw'⟩ := spin_collision_rank h₁ i hx t.succ hx₀
      have hk := rank_near_pair (Collision.dimension_succ h₁) ((F).analytic i _ hx)
        ((F).analytic_density i t.succ _ hx) hF v hv' hw'
      have ho := (Q₂ i).coordinates.isOpen.eventually_mem hx
      have hbad := (ho.and ((hf.continuousAt.eventually
        ((Q₂ j).coordinates.isOpen.eventually_mem hj)).and he))
      refine Division.divides hg hr' hrz hn ?_
      filter_upwards [ho,hv,hk,hbad.eventually_nhds,hr'.eventually_analyticAt]
        with y hy hY' hF' hb hr'' hzero
      have hs' := Cycles.smooth_frequent h₁ _ ((F).mapsChart i hy)
      exact vertical_tangent (Collision.dimension_succ h₁) ((F).analytic i _ hy) hr'' hzero hF'
        hs' (hb.mono fun _ h => swapped_chart_singular hr h.1 h.2.1 h.2.2.some u) _ hY'.1
    refine ⟨fun y => g' y / r y,hg.div hr' hrz,?_⟩
    filter_upwards [hr'.continuousAt.eventually_ne hrz] with y hy
    field_simp
  obtain ⟨L,hL,h⟩ := hd
  refine ⟨L,hL,?_⟩
  filter_upwards [hv,h] with y hY' hd' v hF
  have H := congrArg (fderiv ℂ r y) (hY'.2.2 v hF)
  change fderiv ℂ r y (Y y) = _ at hd'
  rw [map_smul,hd',smul_eq_mul,mul_left_comm] at H
  exact H

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.JointCap
