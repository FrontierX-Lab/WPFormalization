import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicBendCapRing

/-! Localize the cap square and its angular comparison to the divisor and the radial ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology Filter
open scoped _root_.Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Forget Pieces Forget.Descent WP.External.TopPairing
open Collision (stable_succ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)

namespace Drop

attribute [local instance] finiteType
local notation "S₀" => arrows hr
local notation "Y₀" => realDiagram S₀
local notation "V₀" => cover hr
local notation "d₀" => WP.dimension g (n + 1)
local notation "V" => RealModel d₀
local notation "b₀" => Fin (Exists.choose (finite hr))
local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)

open Physical OpenSmoothChartArrows MeasureTheory WP.External Weak

namespace MeasuredCut

local notation "D₀" => exceptionWeight (baseCover hr) (cover hr) (markedProjection hr)

variable {hr} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)

theorem cap_square_support {ε : ℝ} (he : 0 < ε) (l : b₀) (y : V)
    (hy : K.capSquareDensity ε l y ≠ 0) :
    y ∈ (Y₀).chart (i₀ l) ∧ (D₀ t).squared (sectionAt hr t) (i₀ l) y ≤ ε / 2 := by
  have hw : ((V₀).normalized S₀ l).realWeight y ≠ 0 := left_ne_zero_of_mul hy
  have hx : y ∈ (Y₀).chart (i₀ l) :=
    ((V₀).normalized S₀ l).inside (((V₀).normalized S₀ l).supported _ hw)
  refine ⟨hx, supported hr t he hx ?_⟩
  intro hz
  exact hy (by rw [capSquareDensity, hz, capSquare_zero, mul_zero])

theorem cap_square_ring_support (ε : ℝ) {δ : ℝ} (hd : 0 < δ) (l : b₀) (y : V)
    (hy : K.capSquareRing ε δ l y ≠ 0) :
    y ∈ (Y₀).chart (i₀ l) ∧
      (D₀ t).squared (sectionAt hr t) (i₀ l) y ∈ Set.Icc (δ / 4) (δ / 2) := by
  have hw : ((V₀).normalized S₀ l).realWeight y ≠ 0 := left_ne_zero_of_mul hy
  have hx : y ∈ (Y₀).chart (i₀ l) :=
    ((V₀).normalized S₀ l).inside (((V₀).normalized S₀ l).supported _ hw)
  have hn : fderiv ℝ (K.radialCut δ (i₀ l)) y ≠ 0 := by
    intro he
    apply hy
    rw [K.cap_square_ring]
    simp only [levelCapFlux, he, flux_zero, mul_zero, Finset.sum_const_zero]
  refine ⟨hx, le_of_not_gt fun h => ?_, le_of_not_gt fun h => ?_⟩
  · have h₀ : y ∈ K.capCore δ (i₀ l) := ⟨hx, h⟩
    have he : K.radialCut δ (i₀ l) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
      filter_upwards [(K.core_open δ _).eventually_mem h₀] with z hz
      have h₁ : (D₀ t).squared (sectionAt hr t) (i₀ l) z < δ / 4 := hz.2
      have h₂ : (D₀ t).scaled (sectionAt hr t) δ (i₀ l) z ≤ 0 := by
        unfold Collision.Weight.scaled
        rw [div_mul_eq_mul_div, sub_nonpos, div_le_iff₀ hd]
        linarith
      exact Real.smoothTransition.zero_of_nonpos h₂
    exact hn (by rw [he.fderiv_eq, fderiv_const_apply])
  have hc := ((D₀ t).smooth_sq (sectionAt hr t) (i₀ l)).continuousOn.continuousAt
    (((Y₀).chartOpen _).mem_nhds hx)
  have he : K.radialCut δ (i₀ l) =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
    filter_upwards [hc.eventually (lt_mem_nhds h)] with z hz
    exact K.radial_above hd hz.le
  exact hn (by rw [he.fderiv_eq, fderiv_const_apply])

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
