import Papers.WP.Proof.Coefficients.V5SphereConvolutions.Convolution
import Papers.WP.Proof.External.Classical.FixedGenusBoundedBoundary
import Papers.WP.Proof.Coefficients.V5FixedGenusTails.BoundaryTails

/-! The actual genus-zero one/two prescribed-boundary coefficient tails.
The fixed-box HT theorem and the common Manin--Zograf constant are consumed
on the SAME WP volumes, with unstable initial coefficients retained as zero. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v
namespace WP.V5.Stage1.SphereCap
open Set Filter WP.External WP.Task2.CoefficientsWindows
open WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.FixedGenusTails WP.V5.Stage1.CapProductTails
open scoped _root_.Topology BigOperators

theorem actual_boundary_volume_ratio (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (p : ℕ) (L0 : ℝ) (hL0 : 0 ≤ L0) (L : Fin p→ℝ) (hL : ∀i,L i∈Icc (0:ℝ) L0) :
    Tendsto (fun j : ℕ => wpVolume G 0 (p+j) (extendBoundaryLengths (p+j) L)/
      cuspVolume G 0 (p+j)) atTop (𝓝 (∏i,WP.boundaryFactor WP.y₀ (L i))) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN,hb⟩ := WP.Geometry.Classical.fixed_genus_bounded_boundary P G 0 p L0 hL0
    (ε/2) (by positivity)
  refine ⟨N,?_⟩
  intro j hj
  rw [Real.dist_eq]
  exact (hb j hj L hL).trans_lt (half_lt_self hε)

theorem actual_boundary_coefficient_factor (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (p j : ℕ) (hp : 1 ≤ p) (hj : 3 ≤ j) (L : Fin p→ℝ) :
    boundaryCoefficient P G 0 p L j =
      realCoeff (iteratedDeriv p (Phi P 0)) j *
        (wpVolume G 0 (p+j) (extendBoundaryLengths (p+j) L)/cuspVolume G 0 (p+j)) := by
  have hs : Stable 0 (p+j) := by unfold Stable;omega
  have hc := WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G 0 (p+j) hs (by omega)
  rw [boundaryCoefficient,ite_eq_left hs,cusp_coefficient_geometric P G 0 p j hs]
  field_simp [hc.ne']

/-- One common positive constant before ALL p=1,2 and physical boundary
vectors in ANY fixed box. The tail exponents are p-7/2, not a stable-root
exponent and not a growing-genus formula. -/
theorem actual_planar_boundary_tails (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P) :
    ∃ B : ℝ,0 < B ∧
      (∀p : ℕ,Tendsto (fun j : ℕ => realCoeff (iteratedDeriv p (Phi P 0)) j*WP.xCritical^j/
        Real.rpow ((j:ℝ)+1) ((5*((0:ℕ):ℝ)-5)/2+p-1)) atTop (𝓝 (B/WP.xCritical^p))) ∧
      ∀p : ℕ,1 ≤ p → p ≤ 2 →
      ∀L0 : ℝ,0 ≤ L0 → ∀L : Fin p→ℝ,(∀i,L i∈Icc (0:ℝ) L0) →
        Tendsto (fun j : ℕ => boundaryCoefficient P G 0 p L j*WP.xCritical^j/
          powerTail ((p:ℝ)-7/2) j) atTop
          (𝓝 ((B/WP.xCritical^p)*∏i,WP.boundaryFactor WP.y₀ (L i))) := by
  obtain ⟨B,hB,hbase⟩ := numerical_all_markings_common_constant P G 0
  refine ⟨B,hB,hbase,?_⟩
  intro p hp hp2 L0 hL0 L hL
  have hc := hbase p
  have ht := hc.mul (actual_boundary_volume_ratio P G p L0 hL0 L hL)
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (3:ℕ)] with j hj
  rw [actual_boundary_coefficient_factor P G p j hp hj L]
  have he : (5*((0:ℕ):ℝ)-5)/2+p-1=(p:ℝ)-7/2 := by ring
  rw [he]
  change _ = _/powerTail ((p:ℝ)-7/2) j
  dsimp only [powerTail]
  simp only [Real.rpow_eq_pow]
  ring
end WP.V5.Stage1.SphereCap
