import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPOrbitSquare

/-! The null directions of the projective trace are exactly those with zero Beltrami
  differential. -/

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

open MeasureTheory Relative
local notation "J₁" => Hermitian.J (WP.dimension g n)

theorem OrbitCharts.norm_density (h : OrbitCharts S hx a)
    (u : Model (WP.dimension g n)) (i : Fin S.size) (z : ℂ) :
    projectiveDensity χ₀ a u (J₁ u) i z = (χ₀).weight i i (x, z) *
      (4 * Real.exp (poincareLog (a i) (x, z)) *
      Complex.normSq (tangent J₁ (poincareLog (a i)) u (x, z))) := by
  obtain ⟨f, A, hf, ha, he⟩ := h.curvature S hx
  rw [he, density_norm complex_square hf.1]
  by_cases hw : (χ₀).weight i i (x, z) = 0
  · simp only [hw, zero_mul]
  have ht := log_recovered (ha i z (Or.inl (subset_tsupport _ hw)))
  have hm := mu_germ (ht.fun_comp Complex.ofReal)
    (ver (Model (WP.dimension g n)) 1, ver (Model (WP.dimension g n)) Complex.I) (basePair J₁ u)
  have hu : tangent J₁ (f i) u (x, z) = tangent J₁ (poincareLog (a i)) u (x, z) :=
    hm.self_of_nhds
  rw [ht.self_of_nhds, hu]

theorem OrbitCharts.nonnegative (h : OrbitCharts S hx a) (u : Model (WP.dimension g n)) :
    0 ≤ projectiveIntegral χ₀ a u (J₁ u) := by
  refine Finset.sum_nonneg fun i _ => integral_nonneg fun z => ?_
  rw [Pi.zero_apply, h.norm_density S hx]
  exact mul_nonneg (weight_nonnegative S hx _ _)
    (mul_nonneg (by positivity) (Complex.normSq_nonneg _))

theorem OrbitCharts.positive_iff (h : OrbitCharts S hx a) (u : Model (WP.dimension g n)) :
    0 < projectiveIntegral χ₀ a u (J₁ u) ↔
      ∃ i z, 0 < (χ₀).weight i i (x, z) ∧ tangent J₁ (poincareLog (a i)) u (x, z) ≠ 0 := by
  constructor
  · contrapose!
    intro hn
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro i _
    have hz : projectiveDensity χ₀ a u (J₁ u) i = 0 := by
      funext z
      rw [h.norm_density S hx]
      rcases (weight_nonnegative S hx i z).eq_or_lt with hw | hw
      · rw [← hw, zero_mul, Pi.zero_apply]
      rw [hn i z hw, map_zero, mul_zero, mul_zero, Pi.zero_apply]
    rw [hz]
    exact integral_zero _ _
  rintro ⟨i, z, hw, ht⟩
  obtain ⟨f, A, hf, ha, _⟩ := h.curvature S hx
  rw [projective_integral hf.1 ha]
  refine positive hf complex_square (weight_nonnegative S hx) u
    (hf.square_finite _ _) ⟨i, z, hw, ?_⟩
  have he := log_recovered (ha i z (Or.inl (subset_tsupport _ hw.ne')))
  have hm := mu_germ (he.fun_comp Complex.ofReal)
    (ver (Model (WP.dimension g n)) 1, ver (Model (WP.dimension g n)) Complex.I) (basePair J₁ u)
  exact fun hv => ht (hm.self_of_nhds.symm.trans hv)

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
