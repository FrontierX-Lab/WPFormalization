import Papers.WP.Proof.Statements.V5.CoefficientsWindows.VolumeComponents
import Papers.WP.Proof.Analysis.BesselDictionary
import Papers.WP.Proof.Analysis.BoundaryFactorBasic
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCloseGeometry

/-! Bounded geodesic boundaries on the same moduli spaces as the absolute expansion. -/

namespace WP

open Filter Set External Task2.CoefficientsWindows
open scoped _root_.Topology
open AlgebraicGeometry.MarkedCurves.StableReal.Joint (measuredCusp)
open AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
  (jointGeometry jointTheory joint_identifier)

theorem actual_boundary_factor_endpoints (L : ℝ) :
    boundaryFactor 0 L = (if L = 0 then 1 else Real.sinh (L/2)/(L/2)) ∧
    boundaryFactor y₀ L = (I₀ (firstJ₀Zero*L/(2*Real.pi))).re ∧
    ∀ Y : ℝ, boundaryFactor Y 0 = 1 := by
  obtain ⟨ha,hb⟩ := boundary_factor_endpoints L
  refine ⟨ha, ?_, boundaryFactor_zero_length⟩
  have hj : 2 * Real.sqrt y₀ = firstJ₀Zero := by
    rw [y₀_eq_firstJ0Zero, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq firstJ0Zero_pos.le,
      show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
    ring
  rw [hb, ← hj]
  push_cast
  ring_nf

theorem actual_boundary_generating_converges (g p : ℕ) (hg : 2 ≤ g) (hp : 1 ≤ p)
    (L : Fin p → ℝ) (hL : ∀ i, 0 ≤ L i) (z : ℂ) (hz : ‖z‖ < xCritical) :
    HasSum (fun k : ℕ =>
      (wpVolume jointGeometry g (p+k) (extendBoundaryLengths (p+k) L) : ℂ)*z^k /
        ((2*(Real.pi : ℂ)^2)^(dimension g (p+k))*(k.factorial : ℂ)))
      (geometricBoundaryGenerating jointTheory jointGeometry g p L z) :=
  geometric_boundary_generating_converges jointTheory jointGeometry g p hg hp L hL z hz

theorem actual_boundary_insertion (g p : ℕ) (hg : 2 ≤ g) (hp : 1 ≤ p)
    (L : Fin p → ℝ) (hL : ∀ i, 0 ≤ L i) (Y : ℝ) (hY : Y ∈ Ico 0 y₀) :
    (geometricBoundaryGenerating jointTheory jointGeometry g p L (XR Y)).re /
        (iteratedDeriv p (Phi jointTheory g) (XR Y)).re =
      normalizedBoundaryInsertion jointTheory g p L Y :=
  geometric_boundary_insertion jointTheory jointGeometry g p hg hp L hL Y hY

theorem actual_closed_parameter_boundary_real (p : ℕ) (hp : 1 ≤ p)
    (L₀ : ℝ) (hL₀ : 0 ≤ L₀) :
    ∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, ∀ g : ℕ, G ≤ g → 2 ≤ g →
      ∀ Y ∈ Icc (0 : ℝ) y₀, ∀ L : Fin p → ℝ, (∀ i, L i ∈ Icc 0 L₀) →
        |normalizedBoundaryInsertion jointTheory g p L Y / (∏ i, boundaryFactor Y (L i))-1| ≤
          C/(g : ℝ) :=
  closed_parameter_boundary_real jointTheory p hp L₀ hL₀

theorem actual_boundary_fourier (g p : ℕ) (hg : 2 ≤ g) (hp : 1 ≤ p)
    (L : Fin p → ℝ) (hL : ∀ i, 0 ≤ L i) (x : ℝ) (hx : x ∈ Ioo 0 xCritical) (θ : ℝ) :
    ‖geometricBoundaryGenerating jointTheory jointGeometry g p L
        ((x : ℂ)*Complex.exp (Complex.I*θ))‖ /
        (geometricBoundaryGenerating jointTheory jointGeometry g p L x).re ≤
      ‖universalV jointTheory ((x : ℂ)*Complex.exp (Complex.I*θ)) /
          universalV jointTheory x‖^(complexity g p) :=
  geometric_boundary_fourier jointTheory jointGeometry g p hg hp L hL x hx θ

theorem actual_bounded_boundaries (p : ℕ) (hp : 1 ≤ p)
    (L₀ : ℝ) (hL₀ : 0 ≤ L₀) :
    ∀ ε : ℝ, 0 < ε → ∃ g₀ : ℕ, 2 ≤ g₀ ∧ ∀ g : ℕ, g₀ ≤ g →
      ∀ n : ℕ, p ≤ n → ∀ L : Fin p → ℝ, (∀ i, L i ∈ Icc 0 L₀) →
        |wpVolume jointGeometry g n (extendBoundaryLengths n L) /
            (measuredCusp g n * ∏ i, boundaryFactor (densityY ((n : ℝ)/g)) (L i))-1| ≤ ε := by
  rw [← joint_identifier.2.2.2.2.2.1]
  exact geometric_bounded_boundaries jointTheory jointGeometry p hp L₀ hL₀

theorem actual_boundary_saddle_mass_ratio (p : ℕ) (hp : 1 ≤ p)
    (L₀ : ℝ) (hL₀ : 0 ≤ L₀) (gs ks : ℕ → ℕ) (xs : ℕ → ℝ)
    (Ls : ℕ → Fin p → ℝ) (hg : Tendsto gs atTop atTop)
    (hx : ∀ j, xs j ∈ Ico (0 : ℝ) xCritical)
    (hsaddle : ∀ j, (complexity (gs j) p : ℝ) * Psi (xs j) = ks j)
    (hL : ∀ j i, Ls j i ∈ Icc (0 : ℝ) L₀) :
    Tendsto (fun j =>
      geometricBoundaryCoefficientMass jointTheory jointGeometry (gs j) p (Ls j) (xs j) (ks j) /
        geometricCuspCoefficientMass jointTheory jointGeometry (gs j) p (xs j) (ks j))
      atTop (𝓝 1) :=
  geometric_boundary_saddle_mass_ratio jointTheory jointGeometry p hp L₀ hL₀
    gs ks xs Ls hg hx hsaddle hL

end WP
