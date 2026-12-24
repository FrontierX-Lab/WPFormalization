import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicAmbientLevelChart
import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.ActualKleinRibbonSheet
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicRegularLeafTrajectoryCharts

/-! The local quotient coordinates of a nonstationary original trajectory. -/

noncomputable section
set_option autoImplicit false
open Set Filter Metric Topology Function
open scoped ContDiff UpperHalfPlane MatrixGroups Manifold

namespace WP.Spectral.RelativeGeodesic

open WP.Geometry.HyperbolicModel ConvexDomain
open WP.Geometry.HyperbolicGaussBonnet
open WP.V5.Stage1.GeodesicNeighborhood

/-- A regular curve of constant first coordinate has nonzero longitudinal
derivative when seen in a smooth inverse chart. -/
theorem regular_level_chart_trajectory_second
    (e : OpenPartialHomeomorph ℂ (ℝ × ℝ)) (p : ℝ → ℂ) (t : ℝ) (r : ℝ)
    (hSrc : p t ∈ e.source) (hP : ContDiffAt ℝ ∞ p t) (hD : deriv p t ≠ 0)
    (hF : ContDiffAt ℝ ∞ e (p t)) (hInv : ContDiffAt ℝ ∞ e.symm (e (p t)))
    (hFirst : (fun s => (e (p s)).1) =ᶠ[𝓝 t] fun _ => r) :
    ContDiffAt ℝ ∞ (fun s => (e (p s)).2) t ∧
      deriv (fun s => (e (p s)).2) t ≠ 0 := by
  let q : ℝ → ℝ × ℝ := e ∘ p
  have hq : ContDiffAt ℝ ∞ q t := hF.comp t hP
  have hS : ContDiffAt ℝ ∞ (fun s => (q s).2) t := hq.snd
  refine ⟨hS, ?_⟩
  intro hzero
  have hFirstZero : deriv (fun s => (q s).1) t = 0 := by
    change deriv (fun s => (e (p s)).1) t = 0
    rw [hFirst.deriv_eq, deriv_const]
  have hDeriv : HasDerivAt q (0, 0) t :=
    ((hq.fst.differentiableAt (by simp)).hasDerivAt.congr_deriv hFirstZero).prodMk
      ((hS.differentiableAt (by simp)).hasDerivAt.congr_deriv hzero)
  have hDeriv' : HasDerivAt q 0 t := hDeriv
  have hBack : (e.symm ∘ q) =ᶠ[𝓝 t] p := by
    filter_upwards [hP.continuousAt (e.open_source.mem_nhds hSrc)] with s hs
    exact e.left_inv hs
  have hZero := (hInv.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hDeriv'
  have hz := hZero.deriv
  rw [hBack.deriv_eq, map_zero] at hz
  exact hD hz

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Shrink a Klein chart to a genuine injective orbit sheet on which the
original physical piece and the cutoff neighborhood are read literally. -/
theorem AmbientLevelKleinChart.exists_original_orbit_chart
    {C : Set ℍ} {F : OrbitSurface Γ → ℝ} {z : ℍ} {r : ℝ}
    (c : AmbientLevelKleinChart Γ C F z r) (hInv : Invariant Γ C)
    (W : Set (OrbitSurface Γ)) (hW : IsOpen W) (hzW : OrbitSurface.projection Γ z ∈ W) :
    ∃ (Ω : Set ℍ) (e : OpenPartialHomeomorph (OrbitSurface Γ) (ℝ × ℝ)),
      IsOpen Ω ∧ z ∈ Ω ∧ e.source = OrbitSurface.projection Γ '' Ω ∧
      (∀ w ∈ Ω, e (OrbitSurface.projection Γ w) = c.coords (klein w)) ∧
      (∀ x ∈ e.source, x ∈ W ∧ (e x).1 = F x ∧
        (x ∈ imageDomain Γ C ↔ (e x).2 ∈ c.second_set)) := by
  obtain ⟨ε, hε, hIso⟩ := OrbitSurface.exists_ball_projection_isometry Γ z
  let Ω := ball z ε ∩ (c.neighborhood ∩
    (klein ⁻¹' c.coords.source ∩ OrbitSurface.projection Γ ⁻¹' W))
  have hΩ : IsOpen Ω := isOpen_ball.inter (c.isOpen.inter
    ((c.coords.open_source.preimage continuous_klein).inter
      (hW.preimage (OrbitSurface.continuous_projection Γ))))
  have hzΩ : z ∈ Ω := ⟨mem_ball_self hε, c.center_mem, c.source_mem, hzW⟩
  have hOn : InjOn (OrbitSurface.projection Γ) Ω := by
    intro x hx y hy hxy
    have hxy' : (fun w : ball z ε => OrbitSurface.projection Γ w.val) ⟨x, hx.1⟩ =
        (fun w : ball z ε => OrbitSurface.projection Γ w.val) ⟨y, hy.1⟩ := hxy
    exact congrArg Subtype.val (hIso.injective hxy')
  obtain ⟨q, hQ, _, hq⟩ := exists_original_klein_projection_chart Ω hΩ hOn
  let e := q.trans c.coords
  have heS : e.source = OrbitSurface.projection Γ '' Ω := by
    rw [show e.source = q.source ∩ q ⁻¹' c.coords.source from rfl, hQ]
    exact inter_eq_left.mpr (by
      rintro _ ⟨w, hw, rfl⟩
      change q (OrbitSurface.projection Γ w) ∈ c.coords.source
      rw [hq w hw]
      exact hw.2.2.1)
  have hew (w : ℍ) (hw : w ∈ Ω) :
      e (OrbitSurface.projection Γ w) = c.coords (klein w) := by
    change c.coords (q (OrbitSurface.projection Γ w)) = _
    rw [hq w hw]
  refine ⟨Ω, e, hΩ, hzΩ, heS, hew, ?_⟩
  intro x hx
  rw [heS] at hx
  obtain ⟨w, hw, rfl⟩ := hx
  rw [hew w hw]
  refine ⟨hw.2.2.2, c.first_value w, ?_⟩
  change w ∈ OrbitSurface.projection Γ ⁻¹' imageDomain Γ C ↔ _
  rw [preimage_imageDomain Γ C hInv]
  exact c.side_iff w hw.2.1

end WP.Spectral.RelativeGeodesic
