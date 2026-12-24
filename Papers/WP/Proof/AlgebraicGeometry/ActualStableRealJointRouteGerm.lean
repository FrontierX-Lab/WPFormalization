import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointRouteInverse
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointRouteKernel
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointRouteChart
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointRouteVertical
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFamilyGerm

/-! A local parametrization through a regular point over an arbitrary stable curve. -/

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

local notation "J" => F.onIndex i
local notation "A" => R J j

local notation "L" => MarkedChartSpan.right (ComparisonChart.span (Landing.chart (F i)))
local notation "M" => MarkedChartSpan.left (Pair.span A)
local notation "B" => pullback.fst L M
local notation "V" => pullback.snd L M

local notation "N" => MarkedChartSpan.right (Pair.span A)
local notation "G" => StableMarkedFamilyOver.family (P.family j)

local notation "o" => IsLocalRing.closedPoint ℂ

local notation "π" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable G)
local notation "X" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable G)
local notation "Total" => Model d × ℂ

set_option maxHeartbeats 1250000 in
-- The same chart must witness the analytic germ and the comparison on a neighborhood.
theorem route_germ [∀ a, SmoothOfRelativeDimension d (Y a).ground]
    (hx : x ∈ (P j).coordinates.domain) (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    {y : Model e} (hy : y ∈ (Q i).coordinates.domain)
    (hreg : F.regularPoint i y hy)
    {w : Point (pullback L M)} (hc : w ≫ V ≫ N = (P j).coordinates.point x)
    (γ : Model e → Point (pullback L M))
    (hγ : letI := (A).affine
          letI := (P J).affine
          PointLift B (F i).point y w γ) :
    ∃ (f : Total → Model e) (H : Total → Point X) (r : Point X → Total),
      f (x,0) = y ∧ ∀ᶠ z in 𝓝 (x, (0 : ℂ)), AnalyticAt ℂ f z ∧
        System.FamilyGerm (P := P) (j := j) H r z ∧ H z = γ (f z) ≫ place F R i j := by
  classical
  let _ := (A).affine
  let _ := (P J).affine
  obtain ⟨b,hb,hy',hb'⟩ := route_base F R i j hx hy hc γ hγ
  obtain ⟨U,hU,u,hu,C,a,ha,ha',hd⟩ := route_chart F R i j hx hy hreg hc γ hγ hb'
  obtain ⟨hi,hbf⟩ := route_kernel F R i j hy hγ.analytic hγ.projects hb hb'
  obtain ⟨v,hv,hn⟩ := route_vertical F R i j hY hZ hy hreg hγ.analytic hγ.projects
  have hab : ∀ v, fderiv ℂ a y v = 0 → fderiv ℂ b y v = 0 := by
    intro v h
    apply (hi v).mpr
    simpa only [Category.assoc, place_base] using congrArg (· ≫ π) (hd v h)
  obtain ⟨f,p,hf,hp,hk⟩ := axis_inverse he ha hb (F.rank_regular hY hZ i hy hreg)
    hbf hab v ((hi v).mpr hv) (fun h => hn (hd v h))
  rw [hy'] at hf hk
  have ht := hk.self_of_nhds.2.1.continuousAt.tendsto
  rw [hf] at ht
  let H := fun z => γ (f z) ≫ place F R i j
  have hg : ∀ᶠ z in 𝓝 (x,(0 : ℂ)), p z ∈ C.domain ∧ C.point (p z) ≫ u = H z := by
    filter_upwards [ht.eventually ha'] with z hz
    rw [hp]
    exact hz
  have hq : ∀ᶠ z in 𝓝 (x,(0 : ℂ)), z.1 ∈ (P j).coordinates.domain ∧
      H z ≫ π = (P j).coordinates.point z.1 := by
    filter_upwards [hk, ht.eventually hb'] with z hz h
    rw [← hz.1]
    refine ⟨h.1,?_⟩
    dsimp only [H]
    rw [Category.assoc, place_base, h.2]
  let D := {z | z ∈ p.source ∧ p z ∈ C.domain ∧ C.point (p z) ≫ u = H z}
  have hd' : D ∈ 𝓝 (x,(0 : ℂ)) := inter_mem (p.open_source.mem_nhds hk.self_of_nhds.2.2.1) hg
  have hj : Set.InjOn H D := by
    rintro z ⟨hz,hz',hz''⟩ t ⟨ht,ht',ht''⟩ h
    exact p.injOn hz ht (C.injOn hz' ht' ((cancel_mono u).mp (hz''.trans (h.trans ht''.symm))))
  let r := Function.invFunOn H D
  have hr' : r ∘ H =ᶠ[𝓝 (x,(0 : ℂ))] id := by
    filter_upwards [hd'] with z hz
    exact hj.leftInvOn_invFunOn hz
  refine ⟨f,H,r,hf,?_⟩
  filter_upwards [hk,hq.eventually_nhds,hg.eventually_nhds,hr'.eventually_nhds]
    with z hz hq' hg' he'
  exact ⟨hz.2.1,⟨hq',he',U,hU,u,hu,C,p,hz.2.2.1,hz.2.2.2.1,hz.2.2.2.2,hg'⟩,rfl⟩

end Passage
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
