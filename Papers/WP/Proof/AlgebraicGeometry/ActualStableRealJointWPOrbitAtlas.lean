import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPOrbitOverlap
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPActualBeltrami

/-! Developing maps that send equal algebraic points to one orbit of a countable group. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open WP.Geometry.Prestable Pieces
open Collision (stable_succ dimension_succ)
open Physical.Liouville Pieces.Moving.FibreIntegral

namespace Surface

attribute [local instance] finiteType
variable {g n : ℕ} {hr : 2 < 2 * g + n}
variable {j : Index (families hr)} {x : Model (WP.dimension g n)}
    (S : System (Drop.forget hr) ((domains hr).curve j x))
    (hx : x ∈ (domains hr j).coordinates.domain)
    [Smooth ((domains hr).curve j x).prestable.projection]
    {a b : Fin S.size → Model (WP.dimension g n) × ℂ → ℂ}

local notation "χ₀" => System.familyCover S (comparisons hr) hx (dimension_succ hr)
  (atlas hr) (atlas (stable_succ hr))

open Physical.Holonomy.Goldman.Periods WP.V5.Spectral.FilledWeightCocycle
open scoped MatrixGroups

local notation "L₁" i => Patch.familyPoint (System.patch S i) (comparisons hr) hx
  (dimension_succ hr) (atlas hr) (atlas (stable_succ hr))
local notation "μ₀" => System.motion S (comparisons hr) hx (dimension_succ hr)
  (atlas hr) (atlas (stable_succ hr))

def OrbitCharts (a : Fin S.size → Model (WP.dimension g n) × ℂ → ℂ) : Prop :=
  (∀ i, ∀ z ∈ closedBall (0 : ℂ) (S.disk i).small.r,
    ∀ᶠ y in 𝓝 (x, z), RegularMap (a i) y) ∧
  ∃ Γ : Model (WP.dimension g n) → Set SL(2, ℝ), (∀ y, (Γ y).Countable) ∧
    ∀ᶠ y in 𝓝 x, ∀ i l, ∀ z ∈ ball (0 : ℂ) (S.disk i).small.r,
      ∀ w ∈ ball (0 : ℂ) (S.disk l).small.r, (L₁ i) (y, z) = (L₁ l) (y, w) →
        ∃ P ∈ Γ y, a i (y, z) = mobiusComplex P (a l (y, w))

theorem in_small {i : Fin S.size} {z : ℂ} (h : locus χ₀ i z) :
    z ∈ ball (0 : ℂ) (S.disk i).small.r := by
  rcases h with h | ⟨l, h | h⟩
  · exact (μ₀).inner i h
  · exact h.1
  exact h.1

theorem OrbitCharts.overlap (h : OrbitCharts S hx a) (i l : Fin S.size)
    (z : ℂ) (hz : z ∈ ((χ₀).change i l).coord.source) :
    Physical.Liouville.Overlap ((χ₀).change i l).F (a i) (a l) (x, z) := by
  obtain ⟨hrg, Γ, hc, he⟩ := h
  let T := (χ₀).change i l
  have ha : AnalyticAt ℂ T.F (x, z) :=
    ((S.patch i).cross_overlap (S.patch l) (comparisons hr) hx (dimension_succ hr)
      (atlas hr) (atlas (stable_succ hr)) (System.Motion.expand i l hz).1).1
  have hi : z ∈ ball (0 : ℂ) (S.disk i).small.r := hz.1
  have hl : (T.F (x, z)).2 ∈ ball (0 : ℂ) (S.disk l).small.r := by
    rw [T.fibre z hz]
    exact (T.coord.map_source hz).1
  refine orbit_overlap hc T.fst ha (hrg i _ (ball_subset_closedBall hi)) ?_ ?_
  · rw [T.fibre z hz] at hl ⊢
    exact hrg l _ (ball_subset_closedBall hl)
  filter_upwards [(continuous_fst.tendsto (x, z)).eventually he,
    (continuous_snd.tendsto (x, z)).eventually (isOpen_ball.eventually_mem hi),
    (continuous_snd.continuousAt.comp ha.continuousAt).eventually (isOpen_ball.eventually_mem hl),
    S.family_position (comparisons hr) hx (dimension_succ hr) (atlas hr)
      (atlas (stable_succ hr)) i l hz] with y hy h₁ h₂ h₃
  have ht : (y.1, (T.F y).2) = T.F y := Prod.ext (T.fst y).symm rfl
  have hu : (L₁ i) y = (L₁ l) (y.1, (T.F y).2) := by
    rw [ht]
    exact h₃.symm
  have hh := hy i l y.2 h₁ (T.F y).2 h₂ hu
  rw [ht] at hh
  exact hh

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
