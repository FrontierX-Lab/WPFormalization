import Papers.WP.Proof.Geometry.ActualFixedPositiveSimpleL1.Ratios
import Papers.WP.Proof.Geometry.ActualDenseSimpleL1.PairDensity
import Papers.WP.Proof.Spectral.ActualCuspDensePlanarPrefix.FixedActualBoundaryPrefix

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open scoped Topology BigOperators
universe u v
namespace WP.V5.PositiveFixedSimple
open Set Filter WP.External WP.RandomGeometry WP.Task2.CoefficientsWindows
open WP.V5.Stage1.PositivePlanar WP.V5.Stage1.TwoPlanarCaps
open WP.V5.Stage1.RegularizedHeat.CuspDensePrefix
open WP.V5.DenseSimple

theorem rootEnd_actual_volume_pos (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g m : ℕ) (hg : 1≤g) (x : Fin 2→ℝ) (hx : ∀e,0≤x e) :
    rootEnd P g m x=wpVolume G g (m+2) (extendBoundaryLengths (m+2) x) := by
  rw [show m+2=2+m by omega,
    WP.Geometry.wpVolume_eq_boundaryVolumeModel P G g (2+m) _
      (by unfold WP.Stable;omega)
      (WP.V5.CoefficientsVolume.extended_lengths_nonnegative 2 (2+m) x hx),
    WP.V5.CoefficientsVolume.extended_lengths_append]
  exact boundaryVolumeModel_zero_prefix_eq_suffix P g m 2 x

theorem two_cap_density_fixed_moving (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u, v} P) (k l : ℕ) (hk : 2 ≤ k) (hl : 2 ≤ l)
    (g : ℕ) (hg : 1≤g) (cs : ℕ→ℕ) (hcs : Tendsto cs atTop atTop)
    (L0 : ℝ) (hL0 : 0 ≤ L0) (xs : ℕ → Fin 2 → ℝ)
    (hbox : ∀ i e, xs i e ∈ Icc (0 : ℝ) L0) :
    Tendsto (fun i => physicalTerm P (g) (cs i) k l (xs i) / (cs i : ℝ)^2 -
      criticalPlanarAllocationDensity P k (xs i 0)*
        criticalPlanarAllocationDensity P l (xs i 1)) atTop (𝓝 0) := by
  let a : ℝ := (xCritical/(2*Real.pi^2))^(k+l-2)
  let A (i : ℕ) := ((cs i).descFactorial (k+l) : ℝ)*
    volumeModel P (g) (cs i-(k+l)+2) /
      (volumeModel P (g) (cs i)*(cs i : ℝ)^2)
  let R (i : ℕ) := rootEnd P (g) (cs i-(k+l)) (xs i) /
    volumeModel P (g) (cs i-(k+l)+2)
  let B (i : ℕ) := ∏ e, boundaryFactor y₀ (xs i e)
  let C (x : Fin 2 → ℝ) := (oneBoundaryEnd P 0 k (x 0)/(k.factorial : ℝ))*
    (oneBoundaryEnd P 0 l (x 1)/(l.factorial : ℝ))
  have hA : Tendsto A atTop (𝓝 a) :=
    (two_leaf_root_prefactor P G g (k+l) (by omega)).comp hcs
  have hAb : ∀ᶠ i in atTop, |A i| ≤ |a|+1 := by
    filter_upwards [Metric.tendsto_nhds.mp hA 1 (by norm_num)] with i hi
    have hh : |A i-a| < 1 := by simpa only [Real.dist_eq] using hi
    have htri : |A i| ≤ |A i-a|+|a| := by
      simpa only [sub_add_cancel] using abs_add_le (A i-a) a
    linarith
  have hR : Tendsto (fun i => R i-B i) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro eps heps
    obtain ⟨N,hN,hbox'⟩ := WP.Geometry.Classical.fixed_genus_bounded_boundary P G g 2 L0 hL0
      (eps/2) (by positivity)
    filter_upwards [hcs.eventually_ge_atTop (N+k+l)] with i hi
    have hb := hbox' (cs i-(k+l)) (by omega) (xs i) (hbox i)
    rw [show 2+(cs i-(k+l))=cs i-(k+l)+2 by omega,
      ←rootEnd_actual_volume_pos P G g _ hg (xs i) (fun e=>(hbox i e).1),
      WP.Geometry.cuspVolume_eq_volumeModel P G g _ (by unfold WP.Stable;omega)] at hb
    simpa only [R,B,Real.dist_eq,sub_zero,abs_sub_comm] using
      lt_of_le_of_lt hb (show eps/2<eps by linarith)
  have hC : Continuous C := by
    unfold C oneBoundaryEnd boundaryVolumeModel
    fun_prop
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hC.continuousOn
  have hCb : ∀ i, |C (xs i)| ≤ M := by
    intro i
    simpa only [Real.norm_eq_abs] using hM (xs i) ⟨fun e => (hbox i e).1,
      fun e => (hbox i e).2⟩
  obtain ⟨D,hD,hDB⟩ := boundaryFactor_product_uniform_compact_bound 2 L0
  have hBb : ∀ i, |B i| ≤ D := by
    intro i
    rw [abs_of_pos (Finset.prod_pos (fun e _ => boundaryFactor_pos _ _))]
    exact hDB y₀ ⟨y₀_pos.le,le_rfl⟩ (xs i) (hbox i)
  have h1 := bdd_le_mul_tendsto_zero' ((|a|+1)*M) (by
    filter_upwards [hAb] with i hi
    rw [abs_mul]
    exact mul_le_mul hi (hCb i) (abs_nonneg _) (by positivity)) hR
  have h2 := bdd_le_mul_tendsto_zero' (D*M) (Eventually.of_forall (fun i => by
    rw [abs_mul]
    exact mul_le_mul (hBb i) (hCb i) (abs_nonneg _) (le_trans (by norm_num) hD)))
    (by simpa only [sub_self] using hA.sub_const a)
  have ht := h1.add h2
  simp only [add_zero] at ht
  apply ht.congr'
  filter_upwards [hcs.eventually_ge_atTop (k+l+3)] with i hni
  have hv := (diagonal_volume_pos_nonempty P (g) (cs i-(k+l)+2)
    (by omega) (by unfold WP.Stable;omega)).ne'
  have hp : physicalTerm P (g) (cs i) k l (xs i) / (cs i : ℝ)^2 =
      A i*R i*C (xs i) := by
    dsimp only [physicalTerm,A,R,C]
    field_simp
  have hc : criticalPlanarAllocationDensity P k (xs i 0)*
      criticalPlanarAllocationDensity P l (xs i 1) = a*B i*C (xs i) := by
    unfold criticalPlanarAllocationDensity a B C
    rw [show k+l-2=(k-1)+(l-1) by omega,pow_add,Fin.prod_univ_two]
    ring
  rw [hp,hc]
  ring


end WP.V5.PositiveFixedSimple
