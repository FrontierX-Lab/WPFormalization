import Papers.WP.Proof.External.Classical.FixedGenusBoundedBoundary
import Papers.WP.Proof.Coefficients.V5VolumeFinalComponents.MarkedParent
import Papers.WP.Proof.Coefficients.V5VolumeFinalComponents.FiniteGenusError
import Papers.WP.Proof.Coefficients.V5VolumeFinalComponents.AccumulatedError
import Papers.WP.Proof.Coefficients.V5PlanarCapSeries.Coefficients
import Papers.WP.Proof.Coefficients.V5PlanarCapSeries.AnalyticUniform
import Papers.WP.Proof.Coefficients.V5PlanarCapSeries.ZeroAndBound
import Papers.WP.Proof.Coefficients.V5CoefficientsVolumeContinuation.ProfileBox
import Papers.WP.Proof.Coefficients.V5CoefficientsVolumeContinuation.SaddleMass
import Papers.WP.Proof.Coefficients.V5CoefficientsVolumeContinuation.BoundaryMajorant
import Papers.WP.Proof.Statements.V5.CoefficientsWindows.VolumeDefinitions
import Papers.WP.Proof.Coefficients.V5CoefficientsVolume.GeometricGenerating
import Papers.WP.Proof.Coefficients.V5CoefficientsVolume.Insertion
import Papers.WP.Proof.Coefficients.V5CoefficientsVolume.FactorialMajorant
import Papers.WP.Proof.Coefficients.V5CoefficientsVolume.ClosedInsertion
import Papers.WP.Proof.Coefficients.V5CoefficientsVolume.Fourier
import Papers.WP.Proof.Coefficients.V5CoefficientsVolume.BoundedBoundaries
import Papers.WP.Proof.Coefficients.V5CoefficientsVolume.Diagonal
import Papers.WP.Proof.Coefficients.V5CoefficientsVolume.DoubleSum
import Papers.WP.Proof.Statements.Boundary
import Papers.WP.Proof.Geometry.Bridge
import Papers.WP.Proof.Volumes.BoundaryRatioAlgebra
import Papers.WP.Proof.Analysis.ChainProfilePrimitive
import Papers.WP.Proof.External.BoundaryVolumeComparison

/-! Task2 statements on an explicitly supplied classical WP geometry.
G is never constructed here. Its finite polynomial/KMZ identities are classical
normalization data, not fields asserting a new asymptotic. All stable genus-zero
ranges use Stable before natural dimension subtraction is interpreted. -/
set_option autoImplicit false
noncomputable section
universe u v
namespace WP.Task2.CoefficientsWindows
open Set Filter Asymptotics MeasureTheory WP.External
open scoped Topology



-- Proposed ID: v5:def:boundary-generating-series.


/-- Convergence is part of the generating-series identification, not inferred
from a totalized tsum evaluated outside its convergence domain. -/
theorem geometric_boundary_generating_converges (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (g p : ℕ) (hg : 2≤g) (hp : 1≤p)
    (L : Fin p → ℝ) (hL : ∀ i, 0≤L i) (z : ℂ) (hz : ‖z‖<xCritical) :
    HasSum (fun k : ℕ =>
      (wpVolume G g (p+k) (extendBoundaryLengths (p+k) L) : ℂ)*z^k /
        ((2*(Real.pi : ℂ)^2)^(dimension g (p+k))*(k.factorial : ℂ)))
      (geometricBoundaryGenerating P G g p L z) := by
  exact WP.V5.CoefficientsVolume.geometric_boundary_generating_converges_proof P G g p hg hp L hL z hz





-- Proposed ID: v5:eq:boundary-insertion.
/-- The quotient is used only subcritically. At Y=y0 its defined double series
is the critical extension; no divergent totalized G/F quotient is asserted. -/
theorem geometric_boundary_insertion (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (g p : ℕ) (hg : 2≤g) (hp : 1≤p)
    (L : Fin p → ℝ) (hL : ∀ i, 0≤L i) (Y : ℝ) (hY : Y∈Ico 0 y₀) :
    (geometricBoundaryGenerating P G g p L (XR Y)).re /
        (iteratedDeriv p (Phi P g) (XR Y)).re =
      normalizedBoundaryInsertion P g p L Y := by
  exact WP.V5.CoefficientsVolume.geometric_boundary_insertion_proof P G g p hg hp L hL Y hY

-- Proposed ID: v5:prop:boundary-factorial-majorant.
/-- Every fixed polynomial moment has one summable majorant on the closed box. -/
theorem boundary_all_moment_majorant (p q : ℕ) (L₀ : ℝ) (hL₀ : 0≤L₀) :
    ∃ C : ℝ, 0<C ∧ ∀ Y∈Icc (0 : ℝ) y₀, ∀ L : Fin p → ℝ,
      (∀ i, L i∈Icc 0 L₀) →
      Summable (fun ab : (Fin p → ℕ) × (Fin p → ℕ) =>
        (((∑ i, ab.2 i : ℕ) : ℝ)+1)^q * boundaryDoubleWeight L Y ab) ∧
      (∑' ab : (Fin p → ℕ) × (Fin p → ℕ),
        (((∑ i, ab.2 i : ℕ) : ℝ)+1)^q * boundaryDoubleWeight L Y ab) ≤ C := by
  exact WP.V5.CoefficientsVolume.boundary_all_moment_majorant_proof p q L₀ hL₀

-- Proposed ID: v5:eq:boundary-real.
theorem closed_parameter_boundary_real (P : PsiTheory) (p : ℕ) (hp : 1≤p)
    (L₀ : ℝ) (hL₀ : 0≤L₀) :
    ∃ C : ℝ, 0<C ∧ ∃ G : ℕ, ∀ g : ℕ, G≤g → 2≤g →
      ∀ Y∈Icc (0 : ℝ) y₀, ∀ L : Fin p → ℝ, (∀ i, L i∈Icc 0 L₀) →
        |normalizedBoundaryInsertion P g p L Y / (∏ i, boundaryFactor Y (L i))-1| ≤
          C/(g : ℝ) := by
  exact WP.V5.CoefficientsVolume.closed_parameter_boundary_real_proof P p hp L₀ hL₀

-- Proposed ID: v5:eq:boundary-fourier.
theorem geometric_boundary_fourier (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (g p : ℕ) (hg : 2≤g) (hp : 1≤p)
    (L : Fin p → ℝ) (hL : ∀ i, 0≤L i) (x : ℝ) (hx : x∈Ioo 0 xCritical) (θ : ℝ) :
    ‖geometricBoundaryGenerating P G g p L ((x : ℂ)*Complex.exp (Complex.I*θ))‖ /
        (geometricBoundaryGenerating P G g p L x).re ≤
      ‖universalV P ((x : ℂ)*Complex.exp (Complex.I*θ))/universalV P x‖^(complexity g p) := by
  exact WP.V5.CoefficientsVolume.geometric_boundary_fourier_proof P G g p hg hp L hL x hx θ

-- Proposed IDs: v5:prop:bounded-boundaries and v5:eq:boundary-uniform.
theorem geometric_bounded_boundaries (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (p : ℕ) (hp : 1≤p)
    (L₀ : ℝ) (hL₀ : 0≤L₀) :
    ∀ ε : ℝ, 0<ε → ∃ g₀ : ℕ, 2≤g₀ ∧ ∀ g : ℕ, g₀≤g →
      ∀ n : ℕ, p≤n → ∀ L : Fin p → ℝ, (∀ i, L i∈Icc 0 L₀) →
        |wpVolume G g n (extendBoundaryLengths n L) /
            (cuspVolume G g n * ∏ i, boundaryFactor (densityY ((n : ℝ)/g)) (L i))-1| ≤ ε := by
  exact WP.V5.CoefficientsVolume.geometric_bounded_boundaries_proof P G p hp L₀ hL₀



-- Proposed IDs: v5:thm:chain and v5:eq:WC2 / v5:eq:WC3.
theorem geometric_full_diagonal_chain (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) :
    (∀ ε : ℝ, 0<ε → ∃ N : ℕ, ∀ g n : ℕ, Stable g n → N≤2*g+n →
      |Real.log (geometricNormalizedVolume P G g n)-((2*(g : ℝ)+n)/2)*
        chainProfile ((n : ℝ)/(2*g+n))| ≤ ε*(2*g+n)) ∧
    (∀ ε : ℝ, 0<ε → ∃ G₀ : ℕ, ∀ N : ℕ, G₀≤N → 2≤N →
      ∀ j : ℕ, j≤N →
        |Real.log (cuspVolume G (N-j) (2*j)/cuspVolume G N 0)/(N : ℝ)-
          chainProfile ((j : ℝ)/N)| ≤ ε) := by
  exact WP.V5.CoefficientsVolume.geometric_full_diagonal_chain_proof P G

-- Proposed ID: v5:ext:boundary-volume-majorant.
theorem geometric_boundary_majorant (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (g n : ℕ) (hs : Stable g n)
    (L : Fin n → ℝ) (hL : ∀ i, 0≤L i) :
    1 ≤ wpVolume G g n L/cuspVolume G g n ∧
    wpVolume G g n L/cuspVolume G g n ≤
      ∏ i, (if L i=0 then 1 else Real.sinh (L i/2)/(L i/2)) ∧
    wpVolume G g n L/cuspVolume G g n ≤ Real.exp ((∑ i, L i)/2) := by
  exact WP.V5.CoefficientsVolume.Continuation.geometric_boundary_majorant_proof P G g n hs L hL


-- Proposed ID: v5:eq:positive-cap-series.


/-- Fixed-support cap identities and the precise exponential boundary majorant. -/
theorem planar_cap_series_properties (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (L : ℝ) (hL : 0≤L) :
    AnalyticOnNhd ℂ (planarCapSeries P G L) (Metric.ball 0 xCritical) ∧
    (∀ x∈Ico (0 : ℝ) xCritical,
      planarCapSeries P G 0 x = iteratedDeriv 1 (Phi P 0) x ∧
      (planarCapSeries P G L x).re ≤
        Real.exp (L/2)*(iteratedDeriv 1 (Phi P 0) x).re) := by
  exact WP.V5.CoefficientsVolume.PlanarCap.planar_cap_series_properties_proof P G L hL

/-- Its convergence is uniform on each stated compact length/weight box. -/
theorem planar_cap_series_uniform (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (R L₀ : ℝ)
    (hR : R∈Ico (0 : ℝ) xCritical) (hL₀ : 0≤L₀) :
    ∀ ε : ℝ, 0<ε → ∃ N : ℕ, ∀ n : ℕ, N≤n →
      ∀ z : ℂ, ‖z‖≤R → ∀ L∈Icc (0 : ℝ) L₀,
        ‖(∑ j ∈ Finset.range n,
            (wpVolume G 0 (j+3) (fun i => if i.val=j+2 then L else 0) : ℂ) *
              z^(j+2)/((2*(Real.pi : ℂ)^2)^j*((j+2).factorial : ℂ))) -
          planarCapSeries P G L z‖ ≤ ε := by
  exact WP.V5.CoefficientsVolume.PlanarCap.planar_cap_series_uniform_proof P G R L₀ hR hL₀

/-- U4 prescribed-boundary coefficient ratio, uniform on a fixed length box. -/
theorem fixed_genus_marked_boundary_factor (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (g p : ℕ) (hs : Stable g p)
    (L₀ : ℝ) (hL₀ : 0≤L₀) :
    ∀ ε : ℝ, 0<ε → ∃ N : ℕ, ∀ j : ℕ, N≤j →
      ∀ L : Fin p → ℝ, (∀ i, L i∈Icc 0 L₀) →
        |wpVolume G g (p+j) (extendBoundaryLengths (p+j) L)/cuspVolume G g (p+j)-
          ∏ i, boundaryFactor y₀ (L i)| ≤ ε := by
  have _ := hs
  intro ε hε
  obtain ⟨N, _hN, hbox⟩ := Geometry.Classical.fixed_genus_bounded_boundary P G g p L₀ hL₀ ε hε
  exact ⟨N, hbox⟩


/-- The profile regularity part of the factorial-majorant target. -/
theorem boundary_profile_box_regular (L₀ : ℝ) (hL₀ : 0≤L₀) :
    ∃ C : ℝ, 0<C ∧ ∀ Y∈Icc (0 : ℝ) y₀, ∀ L∈Icc (0 : ℝ) L₀,
      1≤boundaryFactor Y L ∧ boundaryFactor Y L≤C ∧
      |derivWithin (fun u => boundaryFactor u L) (Icc (0 : ℝ) y₀) Y|≤C := by
  exact WP.V5.CoefficientsVolume.Continuation.boundary_profile_box_regular_proof L₀ hL₀





-- Proposed ID: v5:prop:boundary-saddle-transfer.
/-- The comparison at the exact common saddle is uniform in the fixed length
box and allows x to approach either endpoint at any rate. -/
theorem geometric_boundary_saddle_mass_ratio (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (p : ℕ) (hp : 1≤p)
    (L₀ : ℝ) (hL₀ : 0≤L₀) (gs ks : ℕ → ℕ) (xs : ℕ → ℝ)
    (Ls : ℕ → Fin p → ℝ) (hg : Tendsto gs atTop atTop)
    (hx : ∀ j, xs j∈Ico (0 : ℝ) xCritical)
    (hsaddle : ∀ j, (complexity (gs j) p : ℝ)*Psi (xs j)=ks j)
    (hL : ∀ j i, Ls j i∈Icc (0 : ℝ) L₀) :
    Tendsto (fun j =>
      geometricBoundaryCoefficientMass P G (gs j) p (Ls j) (xs j) (ks j) /
        geometricCuspCoefficientMass P G (gs j) p (xs j) (ks j)) atTop (𝓝 1) := by
  exact WP.V5.CoefficientsVolume.Continuation.geometric_boundary_saddle_mass_ratio_proof P G p hp L₀ hL₀ gs ks xs Ls hg hx hsaddle hL

/-- The zeroth-bracket double series is exactly the product majorant. -/
theorem boundary_double_weight_sum (p : ℕ) (L : Fin p → ℝ)
    (hL : ∀ i, 0≤L i) (Y : ℝ) (hY : Y∈Icc (0 : ℝ) y₀) :
    HasSum (boundaryDoubleWeight L Y) (∏ i, boundaryFactor Y (L i)) := by
  exact WP.V5.CoefficientsVolume.boundary_double_weight_sum_proof p L hL Y hY

/-- Large-genus specialization of the uniform full stable-pair chain. -/
theorem geometric_large_genus_diagonal (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) :
    ∀ ε : ℝ, 0<ε → ∃ g₀ : ℕ, 2≤g₀ ∧ ∀ g : ℕ, g₀≤g → ∀ n : ℕ,
      |Real.log (geometricNormalizedVolume P G g n)-((2*(g : ℝ)+n)/2)*
        chainProfile ((n : ℝ)/(2*g+n))|≤ε*(2*g+n) := by
  exact WP.V5.CoefficientsVolume.geometric_large_genus_diagonal_proof P G

/-- Source accumulated adjacent-cusp replacement error, with one sequence
of errors for every cusp count. This assumes no new asymptotic profile field. -/
theorem geometric_diagonal_accumulated_error (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) :
    ∃ C : ℝ, 0<C ∧ ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      (∀ g : ℕ, 0≤ε g) ∧ ∀ g : ℕ, 2≤g → ∀ n : ℕ,
        |Real.log (geometricNormalizedVolume P G g n)-
          Real.log (geometricNormalizedVolume P G g 0)-
          (∑ j ∈ Finset.range n, WP.Analysis.chainCuspLogProfile ((j : ℝ)/g))|≤
            (n : ℝ)*ε g+C*(1+Real.log (1+(n : ℝ)/g)) := by
  exact WP.V5.CoefficientsVolume.FinalComponents.geometric_diagonal_accumulated_error_proof P G

/-- Parent second/first derivative ratio, tied to the exact cusp saddle. -/
theorem positive_root_derivative (P : PsiTheory) (gs ns : ℕ → ℕ)
    (xs : ℕ → ℝ) (lam : ℝ) (hlam : 0<lam)
    (hg : Tendsto gs atTop atTop)
    (hn : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop (𝓝 lam))
    (hx : ∀ᶠ j in atTop, xs j∈Ioo (0 : ℝ) xCritical ∧
      (2*(gs j : ℝ)-1)*Psi (xs j)=(ns j : ℝ)-1) :
    Tendsto (fun j => ((iteratedDeriv 2 (Phi P (gs j)) (xs j)).re /
      (iteratedDeriv 1 (Phi P (gs j)) (xs j)).re)/((ns j : ℝ)/xs j))
      atTop (𝓝 1) := by
  exact WP.V5.CoefficientsVolume.FinalComponents.positive_root_derivative_proof P gs ns xs lam hlam hg hn hx

end WP.Task2.CoefficientsWindows
