import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicFermiPlacement
import Papers.WP.Proof.Geometry.ActualFiniteCutFullBoundary
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Topology.Order.ProjIcc

/-! Actual lifted coordinates around the full original proper arc. -/

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain
open WP.Geometry.HyperbolicGaussBonnet

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}
local notation "π" => OrbitSurface.projection Γ

/-- A neighbourhood of the entire parameter interval contains a closed
interval with both ends extended. -/
theorem exists_extended_unit_interval_in_open (U : Set ℝ) (hU : IsOpen U)
    (hI : Icc (0 : ℝ) 1 ⊆ U) : ∃ ε : ℝ, 0 < ε ∧ Icc (-ε) (1 + ε) ⊆ U := by
  obtain ⟨r,hr,hR⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (hI (by norm_num : (0 : ℝ) ∈ Icc 0 1)))
  obtain ⟨s,hs,hS⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (hI (by norm_num : (1 : ℝ) ∈ Icc 0 1)))
  let ε := min r s / 2
  have hε : 0 < ε := div_pos (lt_min hr hs) (by norm_num)
  have hεr : ε < r := by dsimp [ε]; linarith [min_le_left r s]
  have hεs : ε < s := by dsimp [ε]; linarith [min_le_right r s]
  refine ⟨ε,hε,?_⟩
  intro t ht
  by_cases h0 : t < 0
  · apply hR
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_neg h0]
    linarith [ht.1]
  · by_cases h1 : t ≤ 1
    · exact hI ⟨le_of_not_gt h0,h1⟩
    · apply hS
      rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr (lt_of_not_ge h1))]
      linarith [ht.2]

/-- Any continuous global lift follows a given continuous original
local lift up to one actual deck element near the chosen parameter. -/
theorem continuous_orbit_lift_eventually_eq_deck_local
    (p : ℝ → OrbitSurface Γ) (Q : C(ℝ, ℍ)) (t : ℝ)
    (hQ : p =ᶠ[𝓝 t] π ∘ Q) (v : ℝ → ℍ) (hv : ContinuousAt v t)
    (hpv : p =ᶠ[𝓝 t] π ∘ v) :
    ∃ γ : Γ, (fun s => γ • v s) =ᶠ[𝓝 t] Q := by
  have he := hpv.eq_of_nhds.symm.trans hQ.eq_of_nhds
  obtain ⟨γ,hγ⟩ := (OrbitSurface.projection_eq_iff Γ (v t) (Q t)).mp he
  obtain ⟨r,hr,hIso⟩ := OrbitSurface.exists_ball_projection_isometry Γ (Q t)
  have hqBall : ∀ᶠ s in 𝓝 t, Q s ∈ ball (Q t) r :=
    Q.continuous.continuousAt (ball_mem_nhds (Q t) hr)
  have hvBall : ∀ᶠ s in 𝓝 t, γ • v s ∈ ball (Q t) r :=
    ((continuous_const_smul γ).continuousAt.comp hv) (hγ.symm ▸ ball_mem_nhds (Q t) hr)
  refine ⟨γ,?_⟩
  filter_upwards [hpv,hQ,hqBall,hvBall] with s hpv' hQ' hq' hv'
  have h := (OrbitSurface.projection_smul Γ γ (v s)).trans (hpv'.symm.trans hQ')
  exact congrArg Subtype.val (hIso.injective (show π (⟨γ • v s,hv'⟩ : ball (Q t) r).val =
    π (⟨Q s,hq'⟩ : ball (Q t) r).val from h))

/-- A proper arc lifts as one continuous curve agreeing with the
specified smooth orbit extension near every original parameter. -/
theorem smoothProperArc_exists_original_regular_lift
    (a : C(unitInterval, Space Γ C)) (ha : smoothProperArc Γ C a) :
    ∃ p : ℝ → OrbitSurface Γ, ∃ Q : C(ℝ, ℍ),
      (∀ t : unitInterval, π (Q t.val) = (a t).val) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, p =ᶠ[𝓝 t] π ∘ Q) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ (fun s => (Q s : ℂ)) t ∧
        deriv (fun s => (Q s : ℂ)) t ≠ 0) ∧
      orbitCurveTransverseAt Γ C p 0 ∧ orbitCurveTransverseAt Γ C p 1 := by
  obtain ⟨_,_,_,_,p,hp,hReg,h0,h1⟩ := ha
  have hC0 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ∀ᶠ s in 𝓝 t, ContinuousAt p s := by
    obtain ⟨v,hv,hD,_⟩ := hReg t ht
    have hE := (eventually_eventually_nhds.2 hv)
    have hD₂ : ContDiffAt ℝ 2 (fun s => (v s : ℂ)) t := hD.of_le (by simp)
    filter_upwards [hE,hD₂.eventually (by simp)] with s he hd
    have hvC : ContinuousAt v s := UpperHalfPlane.isEmbedding_coe.isInducing.continuousAt_iff.mpr
      hd.continuousAt
    have heq : p =ᶠ[𝓝 s] π ∘ v := he
    exact ((OrbitSurface.continuous_projection Γ).continuousAt.comp hvC).congr heq.symm
  obtain ⟨ε,hε,hExt⟩ := exists_extended_unit_interval_in_open
    (interior {s | ContinuousAt p s}) isOpen_interior
    (fun t ht => mem_interior_iff_mem_nhds.mpr (hC0 t ht))
  have hBounds : -ε ≤ 1 + ε := by linarith
  let c := projIcc (-ε) (1 + ε) hBounds
  let p' (s : ℝ) := p (c s).val
  have hpC : Continuous p' := by
    exact (continuousOn_iff_continuous_domRestrict.mp
      (fun s hs => (interior_subset (hExt hs)).continuousWithinAt)).comp continuous_projIcc
  obtain ⟨x,hx⟩ := OrbitSurface.projection_surjective Γ (p' 0)
  let cov := OrbitSurface.projection_isCoveringMap Γ
  obtain ⟨Q,⟨_,hQ⟩,_⟩ := cov.existsUnique_continuousMap_lifts ⟨p',hpC⟩ 0 x hx
  have hQP (t : ℝ) : π (Q t) = p' t := congrFun hQ t
  have hEq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : p =ᶠ[𝓝 t] π ∘ Q := by
    have hB : t ∈ Ioo (-ε) (1 + ε) := by constructor <;> linarith [ht.1,ht.2]
    filter_upwards [isOpen_Ioo.mem_nhds hB] with s hs
    change p s = π (Q s)
    rw [hQP]
    change p s = p (c s).val
    rw [show c s = ⟨s,hs.1.le,hs.2.le⟩ from projIcc_of_mem hBounds ⟨hs.1.le,hs.2.le⟩]
  refine ⟨p,Q,fun t => ((hEq t.val t.property).eq_of_nhds).symm.trans (hp t),hEq,?_,h0,h1⟩
  intro t ht
  obtain ⟨v,hV,hVD,hRegV⟩ := hReg t ht
  have hvC : ContinuousAt v t := UpperHalfPlane.isEmbedding_coe.isInducing.continuousAt_iff.mpr
    hVD.continuousAt
  obtain ⟨γ,hΓ⟩ := continuous_orbit_lift_eventually_eq_deck_local p Q t (hEq t ht) v hvC hV
  have he : (fun s => (((γ : SL(2, ℝ)) • v s : ℍ) : ℂ)) =ᶠ[𝓝 t] (fun s => (Q s : ℂ)) :=
    hΓ.mono (fun s hs => congrArg UpperHalfPlane.coe hs)
  refine ⟨(contDiffAt_moebius_curve (γ : SL(2, ℝ)) hVD).congr_of_eventuallyEq he.symm,?_⟩
  rw [← he.deriv_eq]
  exact deriv_ne_zero_moebius_curve (γ : SL(2, ℝ)) hVD hRegV

/-- A locally twice differentiable coordinate curve along the entire
compact arc can be multiplied by a cutoff equal to one near it. -/
theorem exists_global_twice_smooth_arc_coordinates (q : ℝ → ℂ)
    (hq : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 q t) :
    ∃ r : ℝ → ℂ, ContDiff ℝ 2 r ∧ ∀ t ∈ Icc (0 : ℝ) 1, r =ᶠ[𝓝 t] q := by
  let U := {x | ContDiffAt ℝ 2 q x}
  have hU : IsOpen U := isOpen_iff_mem_nhds.mpr fun t ht => (show ContDiffAt ℝ 2 q t from ht).eventually (by simp)
  obtain ⟨ε,hε,hExt⟩ := exists_extended_unit_interval_in_open U hU hq
  let χ : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 2 + ε / 3,1 / 2 + 2 * ε / 3,by positivity,by linarith⟩
  let r (t : ℝ) := χ t • q t
  have hχU : tsupport (χ : ℝ → ℝ) ⊆ U := by
    rw [χ.tsupport_eq]
    intro x hx
    apply hExt
    rw [mem_closedBall,Real.dist_eq,abs_le] at hx
    have hl := hx.1
    have hr := hx.2
    change -(1 / 2 + 2 * ε / 3) ≤ x - 1/2 at hl
    change x - 1/2 ≤ 1 / 2 + 2 * ε / 3 at hr
    exact ⟨by linarith, by linarith⟩
  refine ⟨r,contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro t
    by_cases ht : t ∈ tsupport (χ : ℝ → ℝ)
    · exact (χ.contDiff (n := 2)).contDiffAt.smul (hχU ht)
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport (χ : ℝ → ℝ)).isOpen_compl.mem_nhds ht] with x hx
      have h0 : χ x = 0 := notMem_support.mp (fun h => hx (subset_tsupport _ h))
      simp [r,h0]
  · intro t ht
    have htB : t ∈ ball (1 / 2 : ℝ) χ.rIn := by
      rw [mem_ball,Real.dist_eq,abs_lt]
      change -(1 / 2 + ε / 3) < t - 1/2 ∧ t - 1/2 < 1 / 2 + ε / 3
      exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
    filter_upwards [isOpen_ball.mem_nhds htB] with x hx
    simp [r,χ.one_of_mem_closedBall (ball_subset_closedBall hx)]

end WP.Spectral.RelativeGeodesic
