import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicRegularLeafFlowBranch
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Smooth level charts control the local image of each regular trajectory. -/

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped ContDiff Interval

namespace WP.Spectral.RelativeGeodesic

/-- Smooth Euclidean vector fields have smooth trajectories on every
open parameter interval on which the equation holds. -/
theorem contDiffOn_of_smooth_autonomous_derivative
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (D : Set E) (hf : ContDiffOn ℝ ∞ f D)
    (p : ℝ → E) (U : Set ℝ) (hU : IsOpen U) (hD : MapsTo p U D)
    (hDeriv : ∀ t ∈ U, HasDerivAt p (f (p t)) t) : ContDiffOn ℝ ∞ p U := by
  rw [contDiffOn_infty]
  have hDiff : DifferentiableOn ℝ p U := fun t ht => (hDeriv t ht).differentiableAt.differentiableWithinAt
  intro n
  induction n with
  | zero => simpa using hDiff.continuousOn
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen hU]
    refine ⟨hDiff,by simp,?_⟩
    exact ((hf.of_le (by simp)).comp ih hD).congr (fun t ht => (hDeriv t ht).deriv)

variable {Z : Type*} [TopologicalSpace Z] [AddAction ℝ Z]

/-- In a regular level chart with an interval of physical transverse
coordinates, the relative orbit contains a neighbourhood of its starting point. -/
theorem flowTimeComponentMap_near_zero_of_level_chart
    (K : Set Z) (y : K) (e : OpenPartialHomeomorph Z (ℝ × ℝ)) (hy : y.val ∈ e.source)
    (c : ℝ) (J : Set ℝ) [OrdConnected J]
    (hChart : ∀ z ∈ e.source, z ∈ K ↔ (e z).1 = c ∧ (e z).2 ∈ J)
    (hF : ContinuousAt (fun t : ℝ => t +ᵥ y.val) 0)
    (hConst : ∀ᶠ t in 𝓝 (0 : ℝ), (e (t +ᵥ y.val)).1 = c)
    (hDeriv : ContDiffAt ℝ 1 (fun t : ℝ => (e (t +ᵥ y.val)).2) 0)
    (hReg : deriv (fun t : ℝ => (e (t +ᵥ y.val)).2) 0 ≠ 0)
    (B : Set ℝ) (hB : IsOpen B) (h0B : (0 : ℝ) ∈ B) :
    flowTimeComponentMap K y.val '' ((Subtype.val : flowTimeComponent K y.val → ℝ) ⁻¹' B) ∈ 𝓝 y := by
  let p (t : ℝ) := t +ᵥ y.val
  let θ (t : ℝ) := (e (p t)).2
  let d := deriv θ 0
  have hθ : ContDiffAt ℝ 1 θ 0 := hDeriv
  have hd : d ≠ 0 := hReg
  have hp0 : p 0 = y.val := zero_vadd _ _
  have hθ0 : θ 0 ∈ J := by
    change (e (p 0)).2 ∈ J
    rw [hp0]
    exact ((hChart y.val hy).mp y.property).2
  let L : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft (Units.mk0 d hd)
  have hL : HasFDerivAt θ (L : ℝ →L[ℝ] ℝ) 0 := by
    have he : (L : ℝ →L[ℝ] ℝ) = (ContinuousLinearMap.toSpanSingleton ℝ d) := by
      apply ContinuousLinearMap.ext
      intro v
      change d * v = v * d
      exact mul_comm _ _
    rw [he]
    exact (hθ.differentiableAt (by simp)).hasDerivAt.hasFDerivAt
  let E := hθ.toOpenPartialHomeomorph θ hL (by simp)
  have hE₀ : (0 : ℝ) ∈ E.source := hθ.mem_toOpenPartialHomeomorph_source hL (by simp)
  have hθD : ContinuousAt (deriv θ) 0 :=
    (show ContDiffAt ℝ 0 (deriv θ) 0 from hθ.derivWithin (by simp)).continuousAt
  have hdPos : 0 < d * deriv θ 0 := mul_self_pos.mpr hd
  have hSign : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < d * deriv θ t :=
    (continuousAt_const.mul hθD) (Ioi_mem_nhds hdPos)
  have hPsrc : ∀ᶠ t in 𝓝 (0 : ℝ), p t ∈ e.source := by
    have h : e.source ∈ 𝓝 (p 0) := by rw [hp0]; exact e.open_source.mem_nhds hy
    exact hF h
  have hNear : ∀ᶠ t : ℝ in 𝓝 0,
      t ∈ B ∧ t ∈ E.source ∧ p t ∈ e.source ∧ (e (p t)).1 = c ∧ 0 < d * deriv θ t := by
    filter_upwards [hB.mem_nhds h0B,E.open_source.mem_nhds hE₀,hPsrc,hConst,hSign] with t hb he hs hc hn
    exact ⟨hb,he,hs,hc,hn⟩
  obtain ⟨ε,hε,hεP⟩ := Metric.eventually_nhds_iff_ball.mp hNear
  let U := ball (0 : ℝ) ε
  have hU₀ : (0 : ℝ) ∈ U := mem_ball_self hε
  have hUE : U ⊆ E.source := fun t ht => (hεP t ht).2.1
  have hMon : MonotoneOn θ U ∨ AntitoneOn θ U := by
    rcases lt_or_gt_of_ne hd with hn | hp
    · right
      apply StrictAntiOn.antitoneOn (strictAntiOn_of_deriv_neg (convex_ball _ _)
        (E.continuousOn.mono hUE) ?_)
      intro t ht
      have h := (hεP t (interior_subset ht)).2.2.2.2
      by_contra! hD
      exact (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg hn.le hD)) h
    · left
      apply StrictMonoOn.monotoneOn (strictMonoOn_of_deriv_pos (convex_ball _ _)
        (E.continuousOn.mono hUE) ?_)
      intro t ht
      have h := (hεP t (interior_subset ht)).2.2.2.2
      by_contra! hD
      exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hp.le hD)) h
  have hθU : IsOpen (θ '' U) := E.isOpen_image_of_subset_source isOpen_ball hUE
  let O := e.source ∩ e ⁻¹' ((univ : Set ℝ) ×ˢ (θ '' U))
  have hO : IsOpen O := e.isOpen_inter_preimage (isOpen_univ.prod hθU)
  have hyO : y.val ∈ O := ⟨hy,trivial,⟨0,hU₀,by simp [θ,hp0]⟩⟩
  refine mem_of_superset ((hO.preimage continuous_subtype_val).mem_nhds hyO) ?_
  intro z hz
  have hz' : z.val ∈ O := hz
  obtain ⟨t,ht,hθt⟩ := hz'.2.2
  have hPt := hεP t ht
  have hzP : p t = z.val := by
    apply e.injOn hPt.2.2.1 hz'.1
    exact Prod.ext (hPt.2.2.2.1.trans ((hChart z.val hz'.1).mp z.property).1.symm) hθt
  have hθtJ : θ t ∈ J := by rw [hθt]; exact ((hChart z.val hz'.1).mp z.property).2
  have hUT : [[(0 : ℝ),t]] ⊆ U := (convex_ball (0 : ℝ) ε).isPreconnected.ordConnected.uIcc_subset hU₀ ht
  have hT : t ∈ flowTimeComponent K y.val := by
    intro s hs
    have hPs := hεP s (hUT hs)
    apply (hChart (p s) hPs.2.2.1).mpr
    refine ⟨hPs.2.2.2.1,?_⟩
    have hJInterval : [[θ 0,θ t]] ⊆ J := (inferInstance : OrdConnected J).uIcc_subset hθ0 hθtJ
    apply hJInterval
    rcases hMon with hm | hm
    · exact (hm.mono hUT).mapsTo_uIcc hs
    · exact (hm.mono hUT).mapsTo_uIcc hs
  exact ⟨⟨t,hT⟩,hPt.1,Subtype.ext hzP⟩

end WP.Spectral.RelativeGeodesic
