import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicRegularLevelPairChart
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualSmoothKlein
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicSmoothLevels
import Papers.WP.Proof.Geometry.CompactConvexPhysicalBoundaryAngles
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap

/-! Smooth local boundary coordinates for the original relative level sets. -/

noncomputable section
set_option autoImplicit false
open Set Filter Metric
open scoped ContDiff UpperHalfPlane MatrixGroups Topology

namespace WP.Spectral.RelativeGeodesic

open WP.Geometry.HyperbolicModel Axial ConvexDomain
open WP.Geometry.HyperbolicGaussBonnet
open WP.V5.Task2.CriticalMoving

/-- In the actual Klein halfplane germ, the prescribed level and the physical
boundary are respectively the first coordinate and the zero second coordinate. -/
theorem exists_actual_regular_level_boundary_chart_at (C : Set ℍ) (o x : ℍ)
    (hclosed : IsClosed C) (hconv : GeodesicallyConvex C)
    (ho : o ∈ interior C) (hgeo : LocallyGeodesicBoundary C) (hx : x ∈ frontier C)
    (f : ℂ → ℝ) (r : ℝ) (hfx : f (x : ℂ) = r)
    (hf : ContDiffOn ℝ ∞ f ActualPDE.upperHalfPlaneSet)
    (hAxis : ∃ (A : SL(2, ℝ)) (U : Set ℍ),
      IsOpen U ∧ x ∈ U ∧ U ∩ frontier C = U ∩ range (conjugateAxis A) ∧
      ∀ t : ℝ, conjugateAxis A t = x →
        deriv (fun s : ℝ => f (conjugateAxis A s : ℍ)) t ≠ 0) :
    ∃ (ρ : ℝ) (e : OpenPartialHomeomorph ℂ (ℝ × ℝ)),
      0 < ρ ∧ klein x ∈ e.source ∧ e (klein x) = (r, 0) ∧
      (∀ w : ℂ, (e w).1 = f (inverseKlein w)) ∧
      (∀ w ∈ ball (klein x) ρ, w ∈ klein '' C ↔ (e w).2 ≤ 0) ∧
      (∀ w ∈ ball (klein x) ρ, w ∈ interior (klein '' C) ↔ (e w).2 < 0) ∧
      ContDiffAt ℝ ∞ e (klein x) ∧ ContDiffAt ℝ ∞ e.symm (e (klein x)) := by
  obtain ⟨P, ρ, hρ, _, hP, h₀, h₁, hAll, hball⟩ :=
    exists_actual_boundary_halfplane_germ C o hclosed hconv ho hgeo x hx
  let a := centerOrientedAffine (boundaryAxisAffine P) (klein o)
  let F : ℂ → ℝ := f ∘ inverseKlein
  have hlin : a.contLinear ≠ 0 := by
    intro h
    have he := a.contLinear_map_vsub (klein o) (klein x)
    rw [h] at he
    change 0 = a (klein o) - a (klein x) at he
    change a (klein x) = 0 at h₁
    change a (klein o) < 0 at h₀
    linarith only [he, h₀, h₁]
  have hFa : ContDiffAt ℝ ∞ F (klein x) := by
    apply ContDiffAt.comp (klein x) _ (actual_inverseKlein_contDiffAt _ (klein_norm_lt_one x))
    rw [inverseKlein_klein]
    apply hf.contDiffAt
    exact (isOpen_lt continuous_const Complex.continuous_im).mem_nhds x.im_pos
  have ha : ContDiffAt ℝ ∞ a (klein x) := a.contDiff.contDiffAt
  have ha' : fderiv ℝ a (klein x) ≠ 0 := by
    rw [a.hasFDerivAt.fderiv]
    exact hlin
  obtain ⟨A, U, hU, hxU, hEq, hder⟩ := hAxis
  obtain ⟨t, ht⟩ : x ∈ range (conjugateAxis A) := by
    exact (hEq.subset ⟨hxU, hx⟩).2
  let q : ℝ → ℂ := fun s => klein (conjugateAxis A s)
  have hqx : q t = klein x := congrArg klein ht
  have hq : ContDiff ℝ ∞ q := totalKleinChart_contDiff.comp
    (WP.V5.Stage1.JointCarrierFlux.contDiff_conjugateAxis_coe A)
  have hFq : deriv (F ∘ q) t ≠ 0 := by
    simpa only [F, q, Function.comp_def, inverseKlein_klein] using hder t ht
  have haq : a ∘ q =ᶠ[𝓝 t] fun _ => 0 := by
    have hnU : ∀ᶠ s in 𝓝 t, conjugateAxis A s ∈ U := by
      have hcont : Continuous (conjugateAxis A) := UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
        (WP.V5.Stage1.JointCarrierFlux.contDiff_conjugateAxis_coe A).continuous
      apply hcont.continuousAt.eventually_mem
      rw [ht]
      exact hU.mem_nhds hxU
    have hnB : ∀ᶠ s in 𝓝 t, q s ∈ ball (klein x) ρ := by
      apply hq.continuous.continuousAt.eventually_mem
      rw [hqx]
      exact isOpen_ball.mem_nhds (mem_ball_self hρ)
    filter_upwards [hnU, hnB] with s hsU hsB
    have hsFront : conjugateAxis A s ∈ frontier C :=
      (hEq.symm.subset ⟨hsU, mem_range_self s⟩).2
    have hsC : q s ∈ klein '' C := ⟨_, hclosed.frontier_subset hsFront, rfl⟩
    change a (q s) = 0
    have hnonpos : a (q s) ≤ 0 := (hball _ hsB).mp hsC
    by_contra hne
    have hneg := hnonpos.lt_of_ne hne
    let O := ball (klein x) ρ ∩ {w | a w < 0}
    have hO : IsOpen O := isOpen_ball.inter (isOpen_lt a.continuous continuous_const)
    have hsub : O ⊆ klein '' C := fun _ hw => (hball _ hw.1).mpr hw.2.le
    have hi : q s ∈ interior (klein '' C) :=
      interior_maximal hsub hO ⟨hsB, hneg⟩
    have hi' : conjugateAxis A s ∈ interior C := by
      rw [← preimage_interior_klein_image C]
      exact hi
    exact disjoint_interior_frontier.le_bot ⟨hi', hsFront⟩
  obtain ⟨e, he, heq, hsymm⟩ :=
    exists_smooth_level_chart_of_boundary_arc F a q t
      (by rwa [hqx]) (by rwa [hqx]) (hq.differentiable (by simp) t) hFq haq
      (by rwa [hqx])
  rw [hqx] at he hsymm
  refine ⟨ρ, e, hρ, he, ?_, fun w => congrArg Prod.fst (heq w), ?_, ?_, ?_, hsymm⟩
  · rw [heq]
    change (f (inverseKlein (klein x)), a (klein x)) = (r, 0)
    rw [inverseKlein_klein, hfx, h₁]
  · intro w hw
    rw [heq]
    exact hball w hw
  · intro w hw
    rw [heq]
    constructor
    · intro hi
      have hne := boundaryAffine_no_zero_domain_interior C P hP w hi
      exact (hAll w (interior_subset hi)).lt_of_ne
        (fun h => hne ((centerOrientedAffine_zero _ _ _).mp h))
    · intro ha
      let O := ball (klein x) ρ ∩ {w | a w < 0}
      have hO : IsOpen O := isOpen_ball.inter (isOpen_lt a.continuous continuous_const)
      exact interior_maximal (fun _ hz => (hball _ hz.1).mpr hz.2.le) hO ⟨hw, ha⟩
  · exact (hFa.prodMk ha).congr_of_eventuallyEq (Filter.Eventually.of_forall heq)

/-- Local coordinates for an original regular level at its physical boundary. -/
theorem exists_actual_regular_level_boundary_chart (C : Set ℍ) (o x : ℍ)
    (hclosed : IsClosed C) (hconv : GeodesicallyConvex C)
    (ho : o ∈ interior C) (hgeo : LocallyGeodesicBoundary C) (hx : x ∈ frontier C)
    (f : ℂ → ℝ) (r : ℝ) (hreg : RegularRelativeLevel C f r) (hfx : f (x : ℂ) = r)
    (hf : ContDiffOn ℝ ∞ f ActualPDE.upperHalfPlaneSet) :
    ∃ (ρ : ℝ) (e : OpenPartialHomeomorph ℂ (ℝ × ℝ)),
      0 < ρ ∧ klein x ∈ e.source ∧ e (klein x) = (r, 0) ∧
      (∀ w : ℂ, (e w).1 = f (inverseKlein w)) ∧
      (∀ w ∈ ball (klein x) ρ, w ∈ klein '' C ↔ (e w).2 ≤ 0) ∧
      ContDiffAt ℝ ∞ e.symm (e (klein x)) := by
  obtain ⟨ρ, e, hρ, he, hCenter, hFirst, hSide, _, _, hInverse⟩ :=
    exists_actual_regular_level_boundary_chart_at C o x hclosed hconv ho hgeo hx f r hfx hf
      (hreg.2 x hx hfx)
  exact ⟨ρ, e, hρ, he, hCenter, hFirst, hSide, hInverse⟩

end WP.Spectral.RelativeGeodesic
