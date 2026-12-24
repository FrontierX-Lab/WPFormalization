import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereFamily

/-! Analytic coordinates of all normalized marks on the actual smooth WP parameter germs. -/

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

open WP.Geometry.ComponentStability WP.Geometry.ProjectiveLineSpecialPoints
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open scoped WP.Geometry.NonzeroProjectiveLine
variable {n : ℕ} (hr : 2 < 2 * 0 + n)

namespace Sphere

open WP.Geometry.Cohomology Physical Pieces
local notation "X₀" => RealModel (WP.dimension 0 n)
local notation "Z₀" => Model (WP.dimension 0 n)
local notation "c₀" => complexify (WP.dimension 0 n)

theorem moving_label (i : Index (families hr)) (x : X₀) (hx : x ∈ smoothOpen hr i)
    (j : Fin n) (hj : j ≠ three hr 2) :
    ∃ f : Z₀ → ℂ, AnalyticAt ℂ f (c₀ x) ∧ ∀ᶠ z in 𝓝 x,
      ∃ _ : Smooth ((domains hr).curve i (c₀ z)).prestable.projection,
        marked hr j = loc hr ((domains hr).curve i (c₀ z)) false (f (c₀ z)) := by
  let C := (domains hr i).coordinates
  let F := (domains hr).family i
  let _ := (domains hr i).affine
  obtain ⟨f, hf, h⟩ := affine_family hr F.ground F.family C.point (c₀ x)
    (C.analytic _ hx.1) ((C.isOpen.eventually_mem hx.1).mono fun _ he => C.ground_eq he)
    hx.2 j hj
  exact ⟨f, hf, (c₀).continuous.continuousAt.eventually h⟩

theorem moves_all (i : Index (families hr)) (x : X₀) (hx : x ∈ smoothOpen hr i) :
    ∃ f : Fin n → Z₀ → ℂ,
      (∀ j, AnalyticAt ℂ (f j) (c₀ x)) ∧ ∀ᶠ z in 𝓝 x,
        ∃ _ : Smooth ((domains hr).curve i (c₀ z)).prestable.projection,
          ∀ j, j ≠ three hr 2 →
            marked hr j = loc hr ((domains hr).curve i (c₀ z)) false (f j (c₀ z)) := by
  classical
  let J := {j // j ≠ three hr 2}
  choose f h₁ h₂ using fun j : J => moving_label hr i x hx j j.property
  let a (j : Fin n) : Z₀ → ℂ := if h : j ≠ three hr 2 then f ⟨j, h⟩ else 0
  refine ⟨a, ?_, ?_⟩
  · intro j
    unfold a
    split
    · exact h₁ _
    · exact analyticAt_const
  filter_upwards [(smooth_open hr i).eventually_mem hx, eventually_all.mpr h₂] with z hz hh
  refine ⟨hz.2, fun j hj => ?_⟩
  unfold a
  split
  · exact (hh ⟨j, hj⟩).choose_spec
  · contradiction

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
