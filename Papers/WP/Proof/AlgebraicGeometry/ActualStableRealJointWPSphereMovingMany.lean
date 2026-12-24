import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereSeveral

/-! Simultaneous normalized motion for every stable sphere with at least four markings. -/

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
variable {n : ℕ} (hr : 2 < 2 * 0 + n)
local notation "V" => Model (WP.dimension 0 n)
local notation "Iₙ" => Fin (n - 3)
variable (i : Index (families hr))
local notation "Y" u:max => Pieces.curve (domains hr) i u

theorem marked_smooth_fibre {x : V} (hx : x ∈ valid hr i) :
    Smooth (Y x).prestable.projection := by
  have h := hx.2
  rwa [ContinuousLinearEquiv.apply_symm_apply] at h

theorem marked_affine {x : V} (hx : x ∈ valid hr i) (j : Fin n) (hj : j ≠ three hr 2) :
    ∃ f : V → ℂ, AnalyticAt ℂ f x ∧ ∀ᶠ y in 𝓝 x, ∃ _ : Smooth (Y y).prestable.projection,
      marked hr j = loc hr (Y y) false (f y) := by
  let C := (domains hr i).coordinates
  let F := (domains hr).family i
  let _ := (domains hr i).affine
  have h := hx.1
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  exact affine_family hr F.ground F.family C.point x (C.analytic _ h)
    ((C.isOpen.eventually_mem h).mono fun _ he => C.ground_eq he) (marked_smooth_fibre hr i hx) j hj


theorem moving_many (hn : 4 ≤ n) (x : V) (hx : x ∈ valid hr i) :
    let _ := marked_smooth_fibre hr i hx
    ∃ (Φ : Iₙ → ℂ → ℂ) (τ : Iₙ → V → ℂ),
      (∀ j, HasCompactSupport (Φ j)) ∧ (∀ j, ContDiff ℝ 1 (Φ j)) ∧
      (∀ j, AnalyticAt ℝ (τ j) x) ∧ (∀ j, τ j x = 0) ∧
      (∀ j, Φ j =ᶠ[𝓝 0] 0) ∧ (∀ w, ∃ j, ∀ k, k ≠ j → Φ k =ᶠ[𝓝 w] 0) ∧
      ∀ᶠ y in 𝓝 x, ∃ (_ : Smooth (Y y).prestable.projection)
        (J : Surface hr (Y x) ≃ₜ Surface hr (Y y)),
        (∀ w, J (loc hr (Y x) false w) =
          loc hr (Y y) false (w + finitePatches Φ (fun j => τ j y) w)) ∧
        ∀ j, J (marked hr j) = marked hr j ∧
          ∀ᶠ z in 𝓝 (marked hr j), ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ J z := by
  let _ := marked_smooth_fibre hr i hx
  choose f hf h using fun j : Iₙ => marked_affine hr i hx (freeMark j) (free_ne hr j 2)
  let a := fun j => f j x
  have ha (j) : marked hr (freeMark j) = loc hr (Y x) false (a j) :=
    (h j).self_of_nhds.choose_spec
  obtain ⟨h₀, h₁, hne⟩ := marks_apart hr (Y x) ha
  obtain ⟨Φ, hs, hc, hz, hu, hA, hd, hshift⟩ := separate_bumps h₀ h₁ hne
  let τ := fun j y => f j y - f j x
  have ht (j) : AnalyticAt ℝ (τ j) x := (hf j).restrictScalars.sub analyticAt_const
  have ht' (j) : τ j x = 0 := sub_self _
  let k : Iₙ := ⟨0, by omega⟩
  refine ⟨Φ, τ, hs, hc, ht, ht', hz, ?_, ?_⟩
  · intro w
    by_cases hh : ∃ j, ¬Φ j =ᶠ[𝓝 w] 0
    · obtain ⟨j, hh⟩ := hh
      exact ⟨j, fun l hl => (hd l j hl w).resolve_right hh⟩
    exact ⟨k, fun l _ => of_not_not fun h => hh ⟨l, h⟩⟩
  have hh : ∀ᶠ y in 𝓝 x, ∀ j, ∃ e : ℂ ≃ₜ ℂ, ∀ z, e z = z + τ j y * Φ j z := by
    refine eventually_all.mpr fun j => ?_
    have hq := (ht j).continuousAt.tendsto
    rw [ht' j] at hq
    exact hq.eventually (hshift j)
  filter_upwards [hh, eventually_all.mpr h] with y hm hy
  obtain ⟨hS, _⟩ := hy k
  obtain ⟨e, he⟩ := finite_motion (t := fun j => τ j y) hd hm
  refine ⟨hS, move_several hr (Y x) (Y y) ha ?_ hs hz hu hA hd e he⟩
  intro j
  rw [show a j + τ j y = f j y by dsimp [a, τ]; abel]
  exact (hy j).choose_spec

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
