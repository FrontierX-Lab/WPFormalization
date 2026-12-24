import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginVisitStripGeometry

/-! A complete original red strip has zero red height at its finite
ideal endpoint, in exactly the root frame used by the contour clock. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

open Set Filter
open scoped UpperHalfPlane MatrixGroups Topology
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicDirichlet

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation

/-- The signed extreme angle of a complete physical red strip identifies
its zero-height ideal endpoint, including when different circular
branches are active on the neighbouring side. -/
theorem finiteOrigin_complete_marked_strip_ideal_height_zero (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (B : SL(2,ℝ)) (l u : ℝ) (hlu : l < u)
    (hStrip : finiteOriginMarkedVisitStripGeometry t R B l u) :
    let H := originRedHeight R.cusps.lift.group (finiteOriginUnitFrame t R)
    (finiteOriginMarkedArcAngle B l = -(Real.pi/2) → H l = 0) ∧
    (finiteOriginMarkedArcAngle B u = Real.pi/2 → H u = 0) := by
  intro H
  let Δ := R.cusps.lift.group
  let P := finiteOriginUnitFrame t R
  let : DiscreteTopology Δ := R.cusps.discrete
  let : IsCancelSMul Δ ℍ := R.cusps.free
  let c := redArcPhysicalCenter B
  let ρ := 1/|B 1 0|
  let a := Real.arccos ((u-c)/ρ)
  let b := Real.arccos ((l-c)/ρ)
  obtain ⟨_,_,_,_,hInterval,hGraph⟩ := hStrip
  change redArcAbscissas c ρ a b = Ioo l u at hInterval
  change EqOn H (redArcBottom c ρ) (redArcAbscissas c ρ a b) at hGraph
  rw [hInterval] at hGraph
  let left := c+ρ*Real.cos b
  let right := c+ρ*Real.cos a
  have hI : Ioo left right = Ioo l u := hInterval
  have hInside : (l+u)/2 ∈ Ioo left right := by
    rw [hI]
    exact ⟨by linarith only [hlu],by linarith only [hlu]⟩
  have hL : left = l := by
    have h := congrArg (fun U : Set ℝ => sInf U) hI
    rwa [csInf_Ioo (hInside.1.trans hInside.2),csInf_Ioo hlu] at h
  have hU : right = u := by
    have h := congrArg (fun U : Set ℝ => sSup U) hI
    rwa [csSup_Ioo (hInside.1.trans hInside.2),csSup_Ioo hlu] at h
  obtain ⟨p,hp,hP⟩ := finiteOriginUnitFrame_primitive t R
  have hZero (x : ℝ) (hx : x ∈ Icc l u) (hZ : redArcBottom c ρ x = 0) :
      H x = 0 := by
    have hx' : x ∈ closure (Ioo l u) := by rwa [closure_Ioo hlu.ne]
    let : NeBot (𝓝[Ioo l u] x) := mem_closure_iff_nhdsWithin_neBot.mp hx'
    have hC : Continuous (redArcBottom c ρ) := by
      unfold redArcBottom
      fun_prop
    have hAll (g : Δ) : originCircleHeight (inFrame P (g:SL(2,ℝ))) x ≤ 0 := by
      have hG : Continuous (originCircleHeight (inFrame P (g:SL(2,ℝ)))) := by
        unfold originCircleHeight
        fun_prop
      have h₀ : ∀ᶠ y in 𝓝[Ioo l u] x, originCircleHeight (inFrame P (g:SL(2,ℝ))) y ≤ redArcBottom c ρ y := by
        filter_upwards [self_mem_nhdsWithin] with y hy
        rw [←hGraph hy]
        exact originCircleHeight_le_originRedHeight Δ P p hp hP g y
      rw [←hZ]
      exact le_of_tendsto_of_tendsto hG.continuousWithinAt hC.continuousWithinAt h₀
    apply le_antisymm _ (originRedHeight_nonnegative Δ P p hp hP x)
    change (sSup (range (fun g : Δ => originCircleHeight (inFrame P (g:SL(2,ℝ))) x))) ≤ 0
    exact csSup_le (range_nonempty _) (by rintro _ ⟨g,rfl⟩; exact hAll g)
  constructor
  · intro hAngle
    have hB : b = Real.pi := by
      change Real.pi/2-b = -(Real.pi/2) at hAngle
      linarith only [hAngle]
    have hPos : l = c-ρ := by
      change c+ρ*Real.cos b = l at hL
      rw [hB,Real.cos_pi] at hL
      linarith only [hL]
    apply hZero l ⟨le_rfl,hlu.le⟩
    rw [hPos,redArcBottom,show ρ^2-(c-ρ-c)^2 = 0 by ring,Real.sqrt_zero]
  · intro hAngle
    have hA : a = 0 := by
      change Real.pi/2-a = Real.pi/2 at hAngle
      linarith only [hAngle]
    have hPos : u = c+ρ := by
      change c+ρ*Real.cos a = u at hU
      rw [hA,Real.cos_zero,mul_one] at hU
      exact hU.symm
    apply hZero u ⟨hlu.le,le_rfl⟩
    rw [hPos,redArcBottom,show ρ^2-(c+ρ-c)^2 = 0 by ring,Real.sqrt_zero]

end WP.V5.Brownian.BC
