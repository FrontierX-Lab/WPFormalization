import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNPhysicalInverse

/-! Logarithmic length sections through genuine marked curves. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

variable {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : BorderedWP.ClassicalFNCoordinates D L)


variable {M : WPSource.GeometricMarkingGroup P}
  {C : BorderedWP.InversePrecompositionAction P L M}

open SmoothCurves WPSource
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "L₀" => (Fin (pantsDimension g n) → ℝ)

open scoped Manifold
namespace Origin

local notation "Test" => Set ((V → X₀) × V)

variable (g n) in
def ray (t : L₀) (l : L₀) : V := (split g n).symm ((fun i => Real.exp (l i)),t)

theorem ray_smooth (t l : L₀) : ContDiffAt ℝ 1 (ray g n t) l := by
  apply contDiffAt_pi.mpr
  intro j
  obtain ⟨b,rfl⟩ := (ordered d₀).surjective j
  cases b with
  | inl i =>
    change ContDiffAt ℝ 1 (fun z => (split g n (ray g n t z)).1 i) l
    simp only [ray,MeasurableEquiv.apply_symm_apply]
    exact (contDiffAt_apply ℝ ℝ i l).exp
  | inr i =>
    change ContDiffAt ℝ 1 (fun z => (split g n (ray g n t z)).2 i) l
    simp only [ray,MeasurableEquiv.apply_symm_apply]
    exact contDiffAt_const

include F in
theorem ray_logs (u : V → X₀) (θ : V → L₀) (x : V) :
    ray g n (θ x) (logs D (u x)) = paired D u θ x := by
  have h (i : Fin d₀) : 0 < cuff D i (u x) := by
    rw [← chart_length F]
    exact (F.chart _).property _
  simp [ray,logs,paired,Real.exp_log,h]

theorem logs_ray (u : V → X₀) (θ : V → L₀) (x : V) (t l : L₀)
    (he : paired D u θ x = ray g n t l) : logs D (u x) = l := by
  funext i
  rw [logs,← paired_length u θ x i,he,ray,MeasurableEquiv.apply_symm_apply,Real.log_exp]

def SectionAt (D : ReferencePants G P g) (S : Test) (l : L₀) : Prop :=
  ∃ (u : V → X₀) (σ : L₀ → V), ∀ᶠ q in 𝓝 l, (u,σ q) ∈ S ∧
    ContinuousAt u (σ q) ∧ ContDiffAt ℝ 1 σ q ∧ logs D (u (σ q)) = q

theorem section_at (N : Scalar hr L) (i : Idx) (u : V → X₀) (x : V)
    (hx : x ∈ smoothOpen hr i) (hp : N.Positive i x) (h : N.Hamiltonian hr D i u x)
    (S : Test) (hrd : Readout F S) (hs : SmoothLengths D S)
    (hu : ∀ᶠ z in 𝓝 x, (u, z) ∈ S ∧ ContinuousAt u z) :
    SectionAt D S (logs D (u x)) := by
  obtain ⟨θ,ψ,hx',hψ,he⟩ := paired_inverse hr F N i u x hx hp h S hrd hs hu.self_of_nhds.1
  let p := ray g n (θ x)
  have h₀ : p (logs D (u x)) = paired D u θ x := ray_logs F u θ x
  have h₁ : ContDiffAt ℝ 1 p (logs D (u x)) := ray_smooth _ _
  have h₂ : ContDiffAt ℝ 1 (ψ ∘ p) (logs D (u x)) := (h₀.symm ▸ hψ).comp _ h₁
  have h₃ := h₂.continuousAt.tendsto
  rw [Function.comp_apply,h₀,hx'] at h₃
  have h₄ := h₁.continuousAt.tendsto
  rw [h₀] at h₄
  refine ⟨u,ψ ∘ p,?_⟩
  filter_upwards [h₃.eventually hu,h₂.eventually (by simp),h₄.eventually he] with q hq hq' he'
  exact ⟨hq.1,hq.2,hq',logs_ray u θ _ _ _ he'⟩

end Origin

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
