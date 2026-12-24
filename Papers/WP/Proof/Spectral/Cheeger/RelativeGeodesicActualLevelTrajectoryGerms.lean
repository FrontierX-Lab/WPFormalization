import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicAmbientLevelChartTrajectory
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualRegularLeafOrbit
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Local relative topology and transversality for the original trajectories. -/

noncomputable section
set_option autoImplicit false
open Set Filter Metric Topology
open scoped ContDiff UpperHalfPlane MatrixGroups Manifold

namespace WP.Spectral.RelativeGeodesic

open WP.Geometry.HyperbolicModel ConvexDomain
open WP.Geometry.HyperbolicGaussBonnet

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- A regular orbit at the level has an original interval or half-interval
chart, and crosses the physical boundary whenever its current lift lies there. -/
theorem actualLevelTrajectoryGerms
    {C : Set ℍ} (hInv : Invariant Γ C) {F : OrbitSurface Γ → ℝ}
    {p : ℝ → OrbitSurface Γ} {W : Set (OrbitSurface Γ)}
    (hW : IsOpen W) (z : ℍ) (hz : z ∈ C) (t r : ℝ)
    (hPz : OrbitSurface.projection Γ z = p t)
    (hpW : p t ∈ W)
    (hS : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ p t)
    (hV : (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) p t) (1 : ℝ) ≠ 0)
    (hFirst : (fun s => F (p s)) =ᶠ[𝓝 t] fun _ => r)
    (c : AmbientLevelKleinChart Γ C F z r) :
    ∃ (e : OpenPartialHomeomorph (OrbitSurface Γ) (ℝ × ℝ)),
      p t ∈ e.source ∧
      (∀ q ∈ e.source, q ∈ W ∧ (e q).1 = F q ∧
        (q ∈ imageDomain Γ C ↔ (e q).2 ∈ c.second_set)) ∧
      ((fun s => (e (p s)).1) =ᶠ[𝓝 t] fun _ => r) ∧
      ContDiffAt ℝ ∞ (fun s => (e (p s)).2) t ∧
      deriv (fun s => (e (p s)).2) t ≠ 0 ∧
      (p t ∈ interior (imageDomain Γ C) ↔ ∀ᶠ s in 𝓝 t, p s ∈ imageDomain Γ C) ∧
      (p t ∉ interior (imageDomain Γ C) → orbitCurveTransverseAt Γ C p t) := by
  obtain ⟨Ω, e, hΩ, hzΩ, heS, heRead, heSide⟩ :=
    c.exists_original_orbit_chart Γ hInv W hW (hPz.symm ▸ hpW)
  have heP : p t ∈ e.source := by rw [heS, ← hPz]; exact mem_image_of_mem _ hzΩ
  have heNear : ∀ᶠ s in 𝓝 t, p s ∈ e.source :=
    hS.continuousAt (e.open_source.mem_nhds heP)
  obtain ⟨q, hqt, hpq, hqS, hqV⟩ :=
    actual_regular_orbit_local_lift_from_manifold_velocity p t z hPz hS hV
  let Q (s : ℝ) := klein (q s)
  have hQz : Q t = klein z := congrArg klein hqt
  have hQsource : Q t ∈ c.coords.source := hQz.symm ▸ c.source_mem
  obtain ⟨hQS, hQV⟩ := actual_klein_curve_smooth_regular_at q t hqS hqV
  have hqNear : ∀ᶠ s in 𝓝 t, q s ∈ Ω := by
    have hqC : ContinuousAt q t := UpperHalfPlane.isEmbedding_coe.continuousAt_iff.mpr
      hqS.continuousAt
    apply hqC.eventually_mem
    rw [hqt]
    exact hΩ.mem_nhds hzΩ
  have hCoordEq : (fun s => e (p s)) =ᶠ[𝓝 t] fun s => c.coords (Q s) := by
    filter_upwards [hpq, hqNear] with s hs hqs
    exact (congrArg e hs).trans (heRead (q s) hqs)
  have heFirst : (fun s => (e (p s)).1) =ᶠ[𝓝 t] fun _ => r := by
    filter_upwards [heNear, hFirst] with s hs hFs
    exact (heSide (p s) hs).2.1.trans hFs
  have hcFirstEq : (fun s => (c.coords (Q s)).1) =ᶠ[𝓝 t] fun s => (e (p s)).1 :=
    hCoordEq.mono fun _ hs => (congrArg Prod.fst hs).symm
  have hcFirst := hcFirstEq.trans heFirst
  obtain ⟨hSecond, hSecNZ⟩ := regular_level_chart_trajectory_second c.coords Q t r
    hQsource hQS hQV (hQz.symm ▸ c.smooth_forward) (hQz.symm ▸ c.smooth_inverse) hcFirst
  have heSecond : (fun s => (e (p s)).2) =ᶠ[𝓝 t] fun s => (c.coords (Q s)).2 :=
    hCoordEq.mono fun _ hs => congrArg Prod.snd hs
  have heSecondSmooth := hSecond.congr_of_eventuallyEq heSecond
  have heSecondNZ : deriv (fun s => (e (p s)).2) t ≠ 0 := heSecond.deriv_eq.symm ▸ hSecNZ
  have hzInt : p t ∈ interior (imageDomain Γ C) ↔ z ∈ interior C := by
    rw [← hPz]
    change z ∈ OrbitSurface.projection Γ ⁻¹' interior (imageDomain Γ C) ↔ _
    rw [preimage_interior Γ C hInv]
  refine ⟨e, heP, heSide, heFirst, heSecondSmooth, heSecondNZ, ?_, ?_⟩
  · rcases c.interior_or_boundary with ⟨hi, hJ⟩ | ⟨hb, hJ, hCenter⟩
    · refine iff_of_true (hzInt.mpr hi) ?_
      filter_upwards [heNear] with s hs
      exact ((heSide _ hs).2.2).mpr (hJ.symm ▸ mem_univ _)
    · refine iff_of_false (fun hi => hb.2 (hzInt.mp hi)) ?_
      intro hAll
      have hMax : IsLocalMax (fun s => (c.coords (Q s)).2) t := by
        have hAt : (c.coords (Q t)).2 = 0 := by rw [hQz, hCenter]
        filter_upwards [heNear, heSecond, hAll] with s hs hE hIn
        have hm := ((heSide _ hs).2.2).mp hIn
        rw [hJ] at hm
        rw [hAt, ← hE]
        exact hm
      exact hSecNZ hMax.deriv_eq_zero
  · intro hn
    rcases c.interior_or_boundary with ⟨hi, _⟩ | ⟨_, hJ, hCenter⟩
    · exact (hn (hzInt.mpr hi)).elim
    · let ρ (w : ℂ) := -(c.coords (totalKleinChart w)).2
      have hρ : ContDiffAt ℝ ∞ ρ (q t : ℂ) := by
        have hAt : totalKleinChart (q t : ℂ) = klein z := hQz
        exact (((hAt.symm ▸ c.smooth_forward).comp (q t : ℂ)
          totalKleinChart_contDiff.contDiffAt).snd).neg
      have hAt : ρ (q t : ℂ) = 0 := by
        change -(c.coords (Q t)).2 = 0
        rw [hQz, hCenter]
        exact neg_zero
      refine ⟨q, ρ, hpq, hqS, hρ, hAt, ?_, ?_⟩
      · rw [hqt]
        filter_upwards [c.isOpen.mem_nhds c.center_mem] with w hw
        have he := c.side_iff w hw
        rw [hJ] at he
        refine he.trans ?_
        change (c.coords (klein w)).2 ≤ 0 ↔ 0 ≤ -(c.coords (klein w)).2
        exact neg_nonneg.symm
      · change deriv (-(fun s => (c.coords (Q s)).2)) t ≠ 0
        have he := ((hSecond.differentiableAt (by simp)).hasDerivAt.neg).deriv
        rw [he]
        exact neg_ne_zero.mpr hSecNZ

end WP.Spectral.RelativeGeodesic
