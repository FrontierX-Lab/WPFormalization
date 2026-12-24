import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPAlgebraizeFinite

/-! Comparison of regular sections with analytic functions on a smooth compact curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Comparison

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre

local notation "k₀" => Spec (CommRingCat.of ℂ)
local notation "o" => IsLocalRing.closedPoint ℂ
variable {g n : ℕ} {hr : 2 < 2 * g + n}
    {C : StableMarkedCurveFamily k₀ g n} [Smooth C.prestable.projection]

local notation "X" => C.prestable.curve
local notation "q" => C.prestable.projection
local notation "M" => Surface hr C
local notation "ev" => actualMarkedOpenEvaluation


open IsManifold
variable {x : Surface hr C} {U : C.prestable.curve.Opens} {f g₁ : Surface hr C → ℂ}

abbrev Hol (f : Surface hr C → ℂ) (x : Surface hr C) :=
  ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) 1 f x

variable (D : Disk C.prestable.projection)
local notation "e" => diskChart hr C D

theorem hol_iff (hx : x ∈ (e).source) :
    Hol f x ↔ AnalyticAt ℂ (f ∘ (e).symm) ((e) x) := by
  have he : (e) ∈ maximalAtlas 𝓘(ℂ) ∞ (M) := subset_maximalAtlas (in_atlas hr C D)
  constructor
  · intro hf
    have hc := contMDiffAt_symm_of_mem_maximalAtlas he ((e).map_source hx)
    have ht : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) 1 f ((e).symm ((e) x)) := by
      rwa [(e).left_inv hx]
    have hh := contMDiffAt_iff_contDiffAt.mp (ht.comp _ (hc.of_le (by simp)))
    have hd := hh.eventually (by simp)
    exact (show DifferentiableOn ℂ (f ∘ (e).symm)
      {z | ContDiffAt ℂ 1 (f ∘ (e).symm) z} from fun _ hz =>
        ((show ContDiffAt ℂ 1 (f ∘ (e).symm) _ from hz).differentiableAt
          one_ne_zero).differentiableWithinAt).analyticAt hd
  · intro h
    have h₀ : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) 1 (f ∘ (e).symm) ((e) x) :=
      contMDiffAt_iff_contDiffAt.mpr h.contDiffAt
    apply (h₀.comp x ((contMDiffAt_of_mem_maximalAtlas he hx).of_le
      (by simp))).congr_of_eventuallyEq
    filter_upwards [(e).open_source.eventually_mem hx] with y hy
    simp only [Function.comp_apply,(e).left_inv hy]

theorem hol_section (s : Γ(X,U)) (hx : site x ∈ U) :
    Hol (readSection s) x := by
  obtain ⟨D,hD⟩ := Surface.covered hr C x
  exact (hol_iff D hD).mpr (section_analytic s D hD (in_open.mp hx))

theorem site_mem (hx : site x ∈ U) : ∀ᶠ y in 𝓝 x, site y ∈ U := by
  obtain ⟨D,hD⟩ := Surface.covered hr C x
  let E := diskChart hr C D
  have h : D.point (E x) = x.point := (coordinate_spec hr D hD).2
  have hm : E x ∈ ball (0 : ℂ) D.r := (coordinate_spec hr D hD).1
  have ht : ⊤ ≤ D.point (E x) ⁻¹ᵁ U := by rw [h]; exact in_open.mp hx
  filter_upwards [E.open_source.eventually_mem hD,
    (E.continuousAt hD).eventually (D.on_open (ball_subset_closedBall hm) ht)] with y hy hv
  apply in_open.mpr
  rwa [← (show D.point (E y) = y.point from (coordinate_spec hr D hy).2)]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Comparison
