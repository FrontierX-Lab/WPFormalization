import Papers.WP.Proof.Geometry.PositivePlanarFirstMoment.CauchyKernel
import Papers.WP.Proof.Geometry.PositivePlanarFirstMoment.SingleCapLimit
import Papers.WP.Proof.Coefficients.V5LeadingFixedDensity.Boundary

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical Topology
universe u v
namespace WP.V5.Stage1.PositivePlanar
open Set Filter WP.External WP.RandomGeometry WP.Task2.CoefficientsWindows
open WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.ActualBoundaryGraph
open WP.V5.Stage1.CompactCapRoot WP.V5.Stage1.MovingRoot WP.V5.Stage1.LeadingLimit

lemma singleton_cap_value (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (L x : ℝ) :
    capProductValue P G 1 (fun _ => 1) (fun _ _ => L) x=
      singleBoundaryValue P G 0 1 (fun _ => L) x := by
  unfold capProductValue capProductSeries
  rw [Fin.prod_univ_one]
  simp only [singleBoundaryValue,boundarySeries,PowerSeries.coeff_mk]

lemma planar_density_normalized (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g n : ℕ) (hg : 2≤g) (hn : 2≤n) (L : ℝ) (hL : 0≤L) :
    planarCutDensity P g n L/(g : ℝ)=
      ((n : ℝ)/(g : ℝ)/((2*Real.pi^2)*primitiveSaddleX g n))*
        boundaryFactor (densityY ((n : ℝ)/(g : ℝ))) L*
        normalizedCapRoot P G 1 (fun _ => 1) (fun _ _ => L) g n 0 1 (fun _ => L) := by
  rw [planar_density_cauchy P G g n hg (by omega) L hL]
  have hx := (general_planar_saddle_mem g n (by omega) hn).1.ne'
  have hparent := (WP.V5.Stage1.GraphCoefficient.marked_coefficient_pos P g 1 (n-1) (by omega) (by unfold Stable;omega)).ne'
  have hb := (boundaryFactor_pos (densityY ((n : ℝ)/(g : ℝ))) L).ne'
  simp only [normalizedCapRoot,ite_eq_left (Nat.zero_le n),Nat.sub_zero,
    Nat.sub_self,pow_zero,one_mul,Nat.cast_zero,Nat.cast_one,zero_sub,zpow_neg_one,
    capProductSeries,Fin.prod_univ_one,parentBoundaryProduct]
  field_simp [hx,hparent,hb]

/-- The literal one-edge limiting density, with the original n/g and
P*x normalizations and the actual SAME-G planar cap series. -/
def positivePlanarDensity (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (lam L : ℝ) : ℝ :=
  lam/((2*Real.pi^2)*XR (densityY lam))*boundaryFactor (densityY lam) L*
    (planarCapSeries P G L (XR (densityY lam))).re

/-- Full moving-length density limit in the positive finite density regime.
The physical length may vary arbitrarily in the entire fixed box, including
zero. All cusp allocations have already been summed in planarCutDensity. -/
theorem planar_density_moving_limit (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (gs ns : ℕ→ℕ) (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0<lam)
    (hd : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop (𝓝 lam))
    (L0 : ℝ) (hL0 : 0≤L0) (Ls : ℕ→ℝ) (hL : ∀j,Ls j∈Icc (0 : ℝ) L0) :
    Tendsto (fun j => planarCutDensity P (gs j) (ns j) (Ls j)/(gs j : ℝ)-
      positivePlanarDensity P G lam (Ls j)) atTop (𝓝 (0 : ℝ)) := by
  have hn := cusps_tendsto_of_positive_density gs ns hg lam hlam hd
  obtain ⟨a,b,ha,hb,hcompact⟩ := actual_parent_eventual_compact gs ns hg lam hlam hd
  let x0 : ℝ := XR (densityY lam)
  have hx0 : x0∈Ioo (0 : ℝ) xCritical := by
    have hs := (Analysis.physicalDensitySaddle_spec (lam/2) (by positivity)).1
    simpa only [show 2*(lam/2)=lam by ring] using hs
  have hparent := actual_parent_tendsto_fixed_density gs ns hg lam hlam hd
  let C (j : ℕ) := capProductValue P G 1 (fun _ => 1) (fun _ _ => Ls j) x0
  let N (j : ℕ) := normalizedCapRoot P G 1 (fun _ => 1) (fun _ _ => Ls j) (gs j) (ns j) 0 1 (fun _ => Ls j)
  let B (j : ℕ) := boundaryFactor (densityY ((ns j : ℝ)/(gs j : ℝ))) (Ls j)
  let B0 (j : ℕ) := boundaryFactor (densityY lam) (Ls j)
  let A (j : ℕ) := (ns j : ℝ)/(gs j : ℝ)/((2*Real.pi^2)*primitiveSaddleX (gs j) (ns j))
  let A0 : ℝ := lam/((2*Real.pi^2)*x0)
  have hNC : Tendsto (fun j => N j-C j) atTop (𝓝 (0 : ℝ)) := by
    exact single_cap_root_limit P G gs ns hg hn a b ha hb hcompact
      x0 ⟨hx0.1.le,hx0.2.le⟩ hparent L0 hL0 Ls hL
  have hY : ∀j,densityY ((ns j : ℝ)/(gs j : ℝ))∈Icc (0 : ℝ) y₀ := fun j =>
    ⟨(Analysis.densityY_spec _ (by positivity)).1.1,(Analysis.densityY_spec _ (by positivity)).1.2.le⟩
  have hY0 : densityY lam∈Icc (0 : ℝ) y₀ :=
    ⟨(Analysis.densityY_spec _ hlam.le).1.1,(Analysis.densityY_spec _ hlam.le).1.2.le⟩
  have hBB : Tendsto (fun j => B j-B0 j) atTop (𝓝 (0 : ℝ)) := by
    simpa only [Fin.prod_univ_one] using moving_boundary_product_difference 1 L0
      (fun j _ => Ls j) (fun j _ => hL j) _ _ hY hY0
      (actual_densityY_tendsto_fixed_density gs ns lam hlam hd)
  have hA : Tendsto A atTop (𝓝 A0) :=
    hd.div (hparent.const_mul (2*Real.pi^2)) (mul_ne_zero (by positivity) hx0.1.ne')
  have hAb : ∀ᶠ j in atTop,|A j|≤|A0|+1 := by
    filter_upwards [Metric.tendsto_nhds.mp hA 1 (by norm_num)] with j hj
    have hh : |A j-A0|<1 := by simpa only [Real.dist_eq] using hj
    have htri : |A j|≤|A j-A0|+|A0| := by
      simpa only [sub_add_cancel] using abs_add_le (A j-A0) A0
    linarith
  obtain ⟨M,hM,hCb⟩ := single_cap_value_bound P G L0
  have hCbound : ∀j,|C j|≤M := by
    intro j
    have hh := hCb (Ls j) (hL j) x0 ⟨hx0.1.le,hx0.2.le⟩
    simpa only [C,abs_of_nonneg hh.1] using hh.2
  obtain ⟨D,hD,hDb⟩ := boundaryFactor_uniform_compact_bound L0
  have hBbound : ∀j,|B j|≤D := by
    intro j
    simpa only [B,abs_of_pos (boundaryFactor_pos _ _)] using hDb _ (hY j) _ (hL j)
  have hB0bound : ∀j,|B0 j|≤D := by
    intro j
    simpa only [B0,abs_of_pos (boundaryFactor_pos _ _)] using hDb _ hY0 _ (hL j)
  have ht1 := bdd_le_mul_tendsto_zero' ((|A0|+1)*D)
    (by filter_upwards [hAb] with j hj;rw [abs_mul];exact mul_le_mul hj (hBbound j) (abs_nonneg _) (by positivity)) hNC
  have ht2 := bdd_le_mul_tendsto_zero' ((|A0|+1)*M)
    (by filter_upwards [hAb] with j hj;rw [abs_mul];exact mul_le_mul hj (hCbound j) (abs_nonneg _) (by positivity)) hBB
  have ht3 := bdd_le_mul_tendsto_zero' (D*M)
    (Eventually.of_forall fun j => by rw [abs_mul];exact mul_le_mul (hB0bound j) (hCbound j) (abs_nonneg _) hD.le)
      (by simpa only [sub_self] using hA.sub_const A0)
  have ht := (ht1.add ht2).add ht3
  simp only [add_zero] at ht
  apply ht.congr'
  filter_upwards [hg.eventually_ge_atTop 2,hn.eventually_ge_atTop 2] with j hgj hnj
  rw [planar_density_normalized P G _ _ hgj hnj _ (hL j).1]
  have hc := CapFunctional.actual_single_cap_is_planar P G (Ls j) (hL j).1 x0 ⟨hx0.1.le,hx0.2⟩
  unfold positivePlanarDensity
  change _ = _ - A0*B0 j*(planarCapSeries P G (Ls j) x0).re
  rw [←hc,←singleton_cap_value P G (Ls j) x0]
  change _=A j*B j*N j-A0*B0 j*C j
  ring

end WP.V5.Stage1.PositivePlanar
