import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSpherePair

/-! Two independent displacements in an actual five-point atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
local notation "G₀" => Spec (CommRingCat.of ℂ)

namespace Surface

open WP.Geometry.Cohomology Physical Pieces
namespace Sphere


open WP.Analysis.PlanarRegularity.Beltrami

open SmoothCurves
local notation "h₅" => (of_decide_eq_true rfl : 2 < 2 * 0 + 5)
local notation "V" => Model (WP.dimension 0 5)
variable (i : Index (families h₅))
local notation "Y" u:max => Pieces.curve (domains h₅) i u

theorem five_smooth_fibre {x : V} (hx : x ∈ valid h₅ i) :
    Smooth (Y x).prestable.projection := by
  have h := hx.2
  rwa [ContinuousLinearEquiv.apply_symm_apply] at h

theorem five_affine {x : V} (hx : x ∈ valid h₅ i) (j : Fin 5) (hj : j ≠ three h₅ 2) :
    ∃ f : V → ℂ, AnalyticAt ℂ f x ∧ ∀ᶠ y in 𝓝 x, ∃ _ : Smooth (Y y).prestable.projection,
      marked h₅ j = loc h₅ (Y y) false (f y) := by
  let C := (domains h₅ i).coordinates
  let F := (domains h₅).family i
  let _ := (domains h₅ i).affine
  have h := hx.1
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  exact affine_family h₅ F.ground F.family C.point x (C.analytic _ h)
    ((C.isOpen.eventually_mem h).mono fun _ he => C.ground_eq he) (five_smooth_fibre i hx) j hj

theorem moving_five (x : V) (hx : x ∈ valid h₅ i) :
    let _ := five_smooth_fibre i hx
    ∃ (φ ψ : ℂ → ℂ) (t u : V → ℂ),
      HasCompactSupport φ ∧ ContDiff ℝ 1 φ ∧ AnalyticAt ℝ t x ∧ t x = 0 ∧ φ =ᶠ[𝓝 0] 0 ∧
      HasCompactSupport ψ ∧ ContDiff ℝ 1 ψ ∧ AnalyticAt ℝ u x ∧ u x = 0 ∧ ψ =ᶠ[𝓝 0] 0 ∧
      (∀ w, φ =ᶠ[𝓝 w] 0 ∨ ψ =ᶠ[𝓝 w] 0) ∧
      ∀ᶠ y in 𝓝 x, ∃ (_ : Smooth (Y y).prestable.projection)
        (J : Surface h₅ (Y x) ≃ₜ Surface h₅ (Y y)),
        (∀ w, J (loc h₅ (Y x) false w) =
          loc h₅ (Y y) false (w + patches φ ψ (t y) (u y) w)) ∧
        ∀ j, J (marked h₅ j) = marked h₅ j ∧
          ∀ᶠ z in 𝓝 (marked h₅ j), ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ J z := by
  let _ := five_smooth_fibre i hx
  obtain ⟨f, hf, h⟩ := five_affine i hx 3 (by decide)
  obtain ⟨g, hg, k⟩ := five_affine i hx 4 (by decide)
  have ha : marked h₅ (3 : Fin 5) = loc h₅ (Y x) false (f x) := h.self_of_nhds.choose_spec
  have hb : marked h₅ (4 : Fin 5) = loc h₅ (Y x) false (g x) := k.self_of_nhds.choose_spec
  obtain ⟨ha₀, ha₁, hb₀, hb₁, hn⟩ := positions (Y x) ha hb
  obtain ⟨φ, hφ, hc, h₀, h₁, h₂, h₃, hshift⟩ := local_displacement ha₀ ha₁ hn
  obtain ⟨ψ, hψ, hd, k₀, k₁, k₂, k₃, k₄⟩ := local_displacement hb₀ hb₁ hn.symm
  have hs (w : ℂ) : φ =ᶠ[𝓝 w] 0 ∨ ψ =ᶠ[𝓝 w] 0 := by
    by_cases hw : dist (f x) (g x) / 2 ≤ dist w (f x)
    · exact .inl (h₃ w hw)
    apply Or.inr
    apply k₃
    rw [dist_comm (g x) (f x)]
    linarith [dist_triangle_left (f x) (g x) w]
  let t := fun y => f y - f x
  let u := fun y => g y - g x
  have ht : AnalyticAt ℝ t x := hf.restrictScalars.sub analyticAt_const
  have hu : AnalyticAt ℝ u x := hg.restrictScalars.sub analyticAt_const
  have ht₀ : t x = 0 := sub_self _
  have hu₀ : u x = 0 := sub_self _
  refine ⟨φ, ψ, t, u, hφ, hc, ht, ht₀, h₀, hψ, hd, hu, hu₀, k₀, hs, ?_⟩
  have ht' := ht.continuousAt.tendsto
  have hu' := hu.continuousAt.tendsto
  rw [ht₀] at ht'
  rw [hu₀] at hu'
  filter_upwards [h, k, ht'.eventually hshift, hu'.eventually k₄] with y hy ky hty huy
  obtain ⟨hS, ha'⟩ := hy
  obtain ⟨_, hb'⟩ := ky
  obtain ⟨e, he⟩ := disjoint_motion hs hty huy
  refine ⟨hS, move_pair (Y x) (Y y) ha hb ?_ ?_ hφ hψ (patch_off h₀ k₀ _ _)
    (patch_off h₁ k₁ _ _) ?_ ?_ e he⟩
  · rw [show f x + t y = f y by dsimp [t]; abel]
    exact ha'
  · rw [show g x + u y = g y by dsimp [u]; abel]
    exact hb'
  · have hh := k₃ (f x) (by rw [dist_comm (g x)]; exact half_le_self dist_nonneg)
    filter_upwards [h₂, hh] with w hw hw'
    simp [patches, hw, hw']
  have hh := h₃ (g x) (by rw [dist_comm (f x)]; exact half_le_self dist_nonneg)
  filter_upwards [k₂, hh] with w hw hw'
  simp [patches, hw, hw']

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
