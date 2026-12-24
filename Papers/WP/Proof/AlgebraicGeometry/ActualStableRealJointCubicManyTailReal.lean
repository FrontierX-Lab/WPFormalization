import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManyTailPath

/-! The real chain rule for the analytically divided collision differential. -/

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
local notation "h₂" => stable_succ hr
local notation "d₁" => WP.dimension g n
local notation "d₂" => WP.dimension g (n + 1)
local notation "J₁" => Index (families hr)
local notation "J₂" => Index (families h₂)
local notation "V₁" => RealModel d₁
local notation "V₂" => RealModel d₂
local notation "W" => Model d₂
local notation "c₁" => complexify d₁
local notation "c₂" => complexify d₂
local notation "Q₂" => source hr
local notation "Y₂" => realDiagram (arrows hr)
local notation "F" => Drop.forget hr
local notation "U" i:max => LocalChart.domain (FramedChart.coordinates (Q₂ i))
variable (τ : Equiv.Perm (Fin (n + 1)))
variable {i j : Index (families (stable_succ hr))}

open Drop.MeasuredCut Physical Physical.SmoothCurves WP.External WP.External.TopPairing
open OpenSmoothChartArrows

set_option maxHeartbeats 2300000 in
-- Realify the complex vertical identity in both charts and the forgetful diagram.
theorem many_real_division {x : V₂} (hx : x ∈ (Y₂).chart i) (t u : Fin n)
    (hst : 2 < 2 * g + (n - 1)) (h₀ : τ 0 ≠ 0) (h₁ : τ u.succ ≠ 0)
    (hz : (sectionAt hr t).coord i x = 0) :
    ∃ (j : J₂) (φ : V₂ → V₂) (G : V₂ → ℂ), ContinuousAt G x ∧
      ∀ᶠ y in 𝓝 x, PairPath (hr := hr) τ i j φ y ∧
        ∀ v, fderiv ℝ ((F).chartMap i) y v = 0 →
          fderiv ℝ ((sectionAt hr u).coord j) (φ y) (fderiv ℝ φ y v) =
            (sectionAt hr u).coord j (φ y) *
              (fderiv ℝ ((sectionAt hr t).coord i) y v * G y) := by
  obtain ⟨j,f,hf,hs,hpath⟩ := many_representative hr τ hx
  let φ := (c₂).symm ∘ f ∘ (c₂)
  have hp := hpath.self_of_nhds
  have hj : f (c₂ x) ∈ U j := by
    have h := hp.2.1
    change (c₂) ((c₂).symm (f (c₂ x))) ∈ U j at h
    rwa [ContinuousLinearEquiv.apply_symm_apply] at h
  have ht : Tendsto (c₂).symm (𝓝 (c₂ x)) (𝓝 x) := by
    simpa using ((c₂).symm.continuous.tendsto (c₂ x))
  have he : ∀ᶠ z in 𝓝 (c₂ x),
      Nonempty (relabelStableFamily ((Q₂).curve i z) τ ⟶ (Q₂).curve j (f z)) := by
    filter_upwards [ht.eventually hp.2.2.2.2] with z h
    simp only [Function.comp_apply,ContinuousLinearEquiv.apply_symm_apply] at h
    exact h
  obtain ⟨G,hG,hd⟩ := many_division hr τ (i := i) (j := j) hx hf hj hs he t u hst h₀ h₁ hz
  let r := (F).density j u ∘ f
  let w := (sectionAt hr u).coord j
  have hr' : AnalyticAt ℂ r (c₂ x) := ((F).analytic_density j u _ hj).comp hf
  have heq : w ∘ φ = r ∘ (c₂) := by
    funext y
    change (F).density j u (c₂ ((c₂).symm (f (c₂ y)))) = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
    rfl
  refine ⟨j,φ,G ∘ (c₂),hG.continuousAt.comp (c₂).continuous.continuousAt,?_⟩
  filter_upwards [hpath,(c₂).continuous.continuousAt.eventually hd,
    (c₂).continuous.continuousAt.eventually hr'.eventually_analyticAt,
    ((Y₂).chartOpen i).eventually_mem hx] with y hp' hd' hr'' hy
  refine ⟨hp',?_⟩
  intro v hv
  have ha := (((F).analytic i _ hy).differentiableAt.hasFDerivAt.restrictScalars ℝ).comp y
    (c₂).hasFDerivAt
  have hb := (c₁).symm.hasFDerivAt.comp y ha
  have hu : fderiv ℂ ((F).onChart i) (c₂ y) (c₂ v) = 0 := by
    rw [Projection.chartMap,hb.fderiv] at hv
    apply (c₁).symm.injective
    rw [map_zero]
    exact hv
  have ht' := (((F).analytic_density i t _ hy).differentiableAt.hasFDerivAt.restrictScalars
    ℝ).comp y (c₂).hasFDerivAt
  have hw : DifferentiableAt ℝ w (φ y) :=
    (((sectionAt hr u).smooth j).contDiffAt
      (((Y₂).chartOpen j).mem_nhds hp'.2.1)).differentiableAt (by simp)
  have hd₀ := ((hr''.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp y
    (c₂).hasFDerivAt).fderiv
  rw [← heq,fderiv_comp y hw (hp'.1.differentiableAt (by simp))] at hd₀
  change (fderiv ℝ w (φ y)).comp (fderiv ℝ φ y) v =
    (w ∘ φ) y * (fderiv ℝ ((F).density i t ∘ ⇑(c₂)) y v * G (c₂ y))
  rw [hd₀,heq,ht'.fderiv]
  exact hd' _ hu

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.JointCap
