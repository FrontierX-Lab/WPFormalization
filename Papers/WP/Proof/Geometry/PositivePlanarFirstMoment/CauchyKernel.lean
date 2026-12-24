import Papers.WP.Proof.Geometry.PositivePlanarFirstMoment.PhysicalKernel

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical Topology
universe u v
namespace WP.V5.Stage1.PositivePlanar
open Set WP.External WP.RandomGeometry WP.Task2.CoefficientsWindows
open WP.V5.Stage1.BoundaryGraph

lemma boundary_coefficient_end (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g m : ℕ) (hs : Stable g (m+1)) (L : ℝ) (hL : 0≤L) :
    boundaryCoefficient P G g 1 (fun _ => L) m=
      oneBoundaryEnd P g m L/((2*Real.pi^2)^(dimension g (m+1))*(m.factorial : ℝ)) := by
  have hs' : Stable g (1+m) := by simpa only [Nat.add_comm] using hs
  rw [boundaryCoefficient,ite_eq_left hs',show 1+m=m+1 by omega,
    oneBoundaryEnd_eq_wpVolume P G g m hs L hL]

/-- The exact n/P cancellation for one planar cap and its genus-g root,
with all factorials and the original physical cusp-first boundary vectors. -/
lemma planar_density_term_coefficient (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g n k : ℕ) (hg : 2≤g) (hn : 1≤n) (hk : 2≤k) (hkn : k≤n)
    (L : ℝ) (hL : 0≤L) :
    (n.descFactorial k : ℝ)/(volumeModel P g n*(k.factorial : ℝ))*
      oneBoundaryEnd P g (n-k) L*oneBoundaryEnd P 0 k L=
      (n : ℝ)/((2*Real.pi^2)*realCoeff (iteratedDeriv 1 (Phi P g)) (n-1))*
        (boundaryCoefficient P G 0 1 (fun _ => L) k*
          boundaryCoefficient P G g 1 (fun _ => L) (n-k)) := by
  have hs : Stable g n := by unfold Stable;omega
  have hsr : Stable g (n-k+1) := by unfold Stable;omega
  have hsc : Stable 0 (k+1) := by unfold Stable;omega
  rw [boundary_coefficient_end P G 0 k hsc L hL,
    boundary_coefficient_end P G g (n-k) hsr L hL,
    parent_coefficient_geometric P G g n hn hs,
    WP.Geometry.cuspVolume_eq_volumeModel P G g n hs]
  have hdim : dimension g n=dimension 0 (k+1)+dimension g (n-k+1)+1 := by
    unfold dimension;omega
  have hpow : (2*Real.pi^2)^(dimension g n)=
      (2*Real.pi^2)^(dimension 0 (k+1))*(2*Real.pi^2)^(dimension g (n-k+1))*(2*Real.pi^2) := by
    rw [hdim,pow_add,pow_add,pow_one]
  rw [hpow]
  have hV : volumeModel P g n≠0 := by
    rw [←WP.Geometry.cuspVolume_eq_volumeModel P G g n hs]
    exact (WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G g n hs (by omega)).ne'
  have hp : (2*Real.pi^2 : ℝ)≠0 := by positivity
  have hfact : ((n-k).factorial : ℝ)*(n.descFactorial k : ℝ)=
      (n : ℝ)*((n-1).factorial : ℝ) := by
    have h := Nat.factorial_mul_descFactorial hkn
    have hnf : n.factorial=n*(n-1).factorial := by
      cases n with
      | zero => omega
      | succ n => simp only [Nat.factorial_succ,Nat.add_sub_cancel]
    rw [hnf] at h
    exact_mod_cast h
  have hf0 : (k.factorial : ℝ)≠0 := by positivity
  have hf1 : ((n-k).factorial : ℝ)≠0 := by positivity
  have hf2 : ((n-1).factorial : ℝ)≠0 := by positivity
  field_simp [hV,hp,hf0,hf1,hf2]
  nlinarith [congrArg (fun t : ℝ => t*oneBoundaryEnd P g (n-k) L*oneBoundaryEnd P 0 k L) hfact]

/-- The actual all-allocation physical density is one literal Cauchy
coefficient. The zero/one-cusp coefficients of the planar factor vanish;
no endpoint allocation or unstable term is discarded by convention. -/
theorem planar_density_cauchy (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g n : ℕ) (hg : 2≤g) (hn : 1≤n) (L : ℝ) (hL : 0≤L) :
    planarCutDensity P g n L=
      (n : ℝ)/((2*Real.pi^2)*realCoeff (iteratedDeriv 1 (Phi P g)) (n-1))*
        PowerSeries.coeff n
          (boundarySeries P G 0 1 (fun _ => L)*boundarySeries P G g 1 (fun _ => L)) := by
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.mul_sum]
  unfold planarCutDensity
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k≤n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  simp only [boundarySeries,PowerSeries.coeff_mk]
  by_cases hks : 2≤k
  · rw [ite_eq_left hks]
    exact planar_density_term_coefficient P G g n k hg hn hks hkn L hL
  · have hs : ¬Stable 0 (1+k) := by unfold Stable;omega
    simp only [ite_eq_right hks,boundaryCoefficient,ite_eq_right hs,zero_mul,mul_zero]

end WP.V5.Stage1.PositivePlanar
