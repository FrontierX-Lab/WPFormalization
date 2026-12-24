import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspAtlas

/-! Family uniqueness for complete finite-area metrics on the marked smooth curve. -/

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

local notation "B₀" => Model (WP.dimension g n)
local notation "X₀" => Point (PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable
  (StableMarkedFamilyOver.family (Pieces.family (domains hr) j))))

variable {f k : Fin S.size → Model (WP.dimension g n) × ℂ → ℝ}

theorem PuncturedDensity.ratio (h : PuncturedDensity S hx f)
    (h' : PuncturedDensity S hx k) (i l : Fin S.size) (z : ℂ)
    (hz : z ∈ ((χ₀).change i l).coord.source) :
    ∀ᶠ p in 𝓝 (x, z), f i p - k i p =
      f l (((χ₀).change i l).F p) - k l (((χ₀).change i l).F p) := by
  filter_upwards [h.change S hx i l hz, h'.change S hx i l hz] with p hp hq
  by_cases ht : atMark S hx i p
  · rw [(hp.1 ht).1, (hp.1 ht).2, (hq.1 ht).1, (hq.1 ht).2]
  apply Real.exp_injective
  rw [Real.exp_sub, Real.exp_sub, div_eq_div_iff (Real.exp_ne_zero _) (Real.exp_ne_zero _),
    hp.2 ht, hq.2 ht]
  ring

theorem PuncturedDensity.unique (h : PuncturedDensity S hx f)
    (h' : PuncturedDensity S hx k) (i : Fin S.size) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) (S.disk i).small.r) : f i =ᶠ[𝓝 (x, z)] k i := by
  have hk := S.family_change (comparisons hr) hx (dimension_succ hr)
    (atlas hr) (atlas (stable_succ hr))
  have hr := ratio_near S hk (h.ratio S hx h')
  have hc : ∀ᶠ y in 𝓝 x, ∀ l, ∀ w ∈ closedBall (0 : ℂ) ((S.disk l).r / 4),
      f l (y, w) = k l (y, w) := by
    apply Physical.Liouville.cusp_comparison (fun l => (S.disk l).r / 4)
    intro l w hw
    have ht := quarter_small S l hw
    exact (h.compare S hx h' l ht).and (hr l ht)
  filter_upwards [hr i hz, (continuous_fst.tendsto (x, z)).eventually hc] with p hp hq
  obtain ⟨l, w, hw, he⟩ := hp
  rw [hq l w (ball_subset_closedBall hw), sub_self] at he
  exact sub_eq_zero.mp he

theorem PuncturedDensity.deformation (h : PuncturedDensity S hx f)
    (h' : PuncturedDensity S hx k) (i : Fin S.size) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) (S.disk i).small.r) (u : B₀) :
    Physical.Liouville.deformation (Hermitian.J _) (f i) u =ᶠ[𝓝 (x, z)]
      Physical.Liouville.deformation (Hermitian.J _) (k i) u :=
  beltrami_germ (h.unique S hx h' i hz) _ _

theorem PuncturedDensity.trace (h : PuncturedDensity S hx f)
    (h' : PuncturedDensity S hx k) : traceDensity χ₀ f = traceDensity χ₀ k := by
  funext u v i z
  by_cases hw : (χ₀).weight i i (x, z) = 0
  · simp only [traceDensity, hw, zero_mul]
  have he := h.deformation S hx h' i ((μ₀).inner i (subset_tsupport _ hw))
  rw [traceDensity, traceDensity, (he u).self_of_nhds, (he v).self_of_nhds]

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
