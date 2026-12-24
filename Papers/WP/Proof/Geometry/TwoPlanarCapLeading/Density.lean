import Papers.WP.Proof.Geometry.TwoPlanarCapLeading.Cauchy
import Papers.WP.Proof.Geometry.TwoPlanarCapLeading.CapRoot
import Papers.WP.Proof.Geometry.PositivePlanarFirstMoment.DensityLimit

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical Topology
universe u v
namespace WP.V5.Stage1.TwoPlanarCaps
open Set Filter WP.External WP.RandomGeometry WP.Task2.CoefficientsWindows
open WP.V5.Stage1.PositivePlanar WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.ActualBoundaryGraph
open WP.V5.Stage1.CompactCapRoot WP.V5.Stage1.MovingRoot WP.V5.Stage1.LeadingLimit

lemma density_normalized (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g n : ℕ) (hg : 2≤g) (hn : 2≤n) (R : Fin 2→ℝ) (hR : ∀i,0≤R i) :
    cutDensity P g n R/(g : ℝ)^2=
      (((n : ℝ)/(g : ℝ)/((2*Real.pi^2)*primitiveSaddleX g n))^2)*
        parentBoundaryProduct g n R*
          normalizedCapRoot P G 2 (fun _ => 1) (fun i _ => R i) g n 0 2 R := by
  rw [cutDensity_cauchy P G g n hg (by omega) R hR]
  have hx := (general_planar_saddle_mem g n (by omega) hn).1.ne'
  have hparent := (WP.V5.Stage1.GraphCoefficient.marked_coefficient_pos P g 1 (n-1) (by omega) (by unfold Stable;omega)).ne'
  have hb : parentBoundaryProduct g n R≠0 :=
    (zero_lt_one.trans_le (one_le_boundaryFactor_product _ R)).ne'
  simp only [normalizedCapRoot,ite_eq_left (Nat.zero_le n),Nat.sub_zero,
    Nat.cast_zero,Nat.cast_ofNat,zero_sub,zpow_neg,
    capProductSeries,Fin.prod_univ_two]
  field_simp [hx,hparent,hb]
  ring

/-- Literal product of the TWO original one-edge density factors. -/
def limitingDensity (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (lam : ℝ) (R : Fin 2→ℝ) : ℝ :=
  positivePlanarDensity P G lam (R 0)*positivePlanarDensity P G lam (R 1)

/-- The complete physical ALL-k,l density, not a fixed-allocation or
shrinking-window substitute, has the joint moving-length g^2 limit. -/
theorem density_moving_limit (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (gs ns : ℕ→ℕ) (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0<lam)
    (hd : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop (𝓝 lam))
    (L0 : ℝ) (hL0 : 0≤L0) (Rs : ℕ→Fin 2→ℝ) (hR : ∀j i,Rs j i∈Icc (0 : ℝ) L0) :
    Tendsto (fun j => cutDensity P (gs j) (ns j) (Rs j)/(gs j : ℝ)^2-
      limitingDensity P G lam (Rs j)) atTop (𝓝 (0 : ℝ)) := by
  have hn := cusps_tendsto_of_positive_density gs ns hg lam hlam hd
  obtain ⟨a,b,ha,hb,hcompact⟩ := actual_parent_eventual_compact gs ns hg lam hlam hd
  let x0 : ℝ := XR (densityY lam)
  have hx0 : x0∈Ioo (0 : ℝ) xCritical := by
    have hs := (Analysis.physicalDensitySaddle_spec (lam/2) (by positivity)).1
    simpa only [show 2*(lam/2)=lam by ring] using hs
  have hparent := actual_parent_tendsto_fixed_density gs ns hg lam hlam hd
  let C (j : ℕ) := capProductValue P G 2 (fun _ => 1) (fun i _ => Rs j i) x0
  let N (j : ℕ) := normalizedCapRoot P G 2 (fun _ => 1) (fun i _ => Rs j i) (gs j) (ns j) 0 2 (Rs j)
  let B (j : ℕ) := parentBoundaryProduct (gs j) (ns j) (Rs j)
  let B0 (j : ℕ) := ∏i,boundaryFactor (densityY lam) (Rs j i)
  let A (j : ℕ) := ((ns j : ℝ)/(gs j : ℝ)/((2*Real.pi^2)*primitiveSaddleX (gs j) (ns j)))^2
  let A0 : ℝ := (lam/((2*Real.pi^2)*x0))^2
  have hNC : Tendsto (fun j => N j-C j) atTop (𝓝 (0 : ℝ)) :=
    two_cap_root_limit P G gs ns hg hn a b ha hb hcompact x0 ⟨hx0.1.le,hx0.2.le⟩ hparent L0 hL0 Rs hR
  have hY : ∀j,densityY ((ns j : ℝ)/(gs j : ℝ))∈Icc (0 : ℝ) y₀ := fun j =>
    ⟨(Analysis.densityY_spec _ (by positivity)).1.1,(Analysis.densityY_spec _ (by positivity)).1.2.le⟩
  have hY0 : densityY lam∈Icc (0 : ℝ) y₀ :=
    ⟨(Analysis.densityY_spec _ hlam.le).1.1,(Analysis.densityY_spec _ hlam.le).1.2.le⟩
  have hBB : Tendsto (fun j => B j-B0 j) atTop (𝓝 (0 : ℝ)) :=
    moving_boundary_product_difference 2 L0 Rs hR _ _ hY hY0
      (actual_densityY_tendsto_fixed_density gs ns lam hlam hd)
  have hA : Tendsto A atTop (𝓝 A0) :=
    (hd.div (hparent.const_mul (2*Real.pi^2)) (mul_ne_zero (by positivity) hx0.1.ne')).pow 2
  have hAb : ∀ᶠj in atTop,|A j|≤|A0|+1 := by
    filter_upwards [Metric.tendsto_nhds.mp hA 1 (by norm_num)] with j hj
    have hh : |A j-A0|<1 := by simpa only [Real.dist_eq] using hj
    have htri : |A j|≤|A j-A0|+|A0| := by simpa only [sub_add_cancel] using abs_add_le (A j-A0) A0
    linarith
  obtain ⟨M,hM,hCb⟩ := two_cap_value_bound P G L0
  have hCbound : ∀j,|C j|≤M := by
    intro j
    have hh := hCb (Rs j) (hR j) x0 ⟨hx0.1.le,hx0.2.le⟩
    simpa only [C,abs_of_nonneg hh.1] using hh.2
  obtain ⟨D,hD,hDb⟩ := boundaryFactor_product_uniform_compact_bound 2 L0
  have hBbound : ∀j,|B j|≤D := by
    intro j
    simpa only [B,parentBoundaryProduct,abs_of_pos (Finset.prod_pos (fun _ _ => boundaryFactor_pos _ _))] using hDb _ (hY j) _ (hR j)
  have hB0bound : ∀j,|B0 j|≤D := by
    intro j
    simpa only [B0,abs_of_pos (Finset.prod_pos (fun _ _ => boundaryFactor_pos _ _))] using hDb _ hY0 _ (hR j)
  have ht1 := bdd_le_mul_tendsto_zero' ((|A0|+1)*D)
    (by filter_upwards [hAb] with j hj;rw [abs_mul];exact mul_le_mul hj (hBbound j) (abs_nonneg _) (by positivity)) hNC
  have ht2 := bdd_le_mul_tendsto_zero' ((|A0|+1)*M)
    (by filter_upwards [hAb] with j hj;rw [abs_mul];exact mul_le_mul hj (hCbound j) (abs_nonneg _) (by positivity)) hBB
  have ht3 := bdd_le_mul_tendsto_zero' (D*M)
    (Eventually.of_forall fun j => by rw [abs_mul];exact mul_le_mul (hB0bound j) (hCbound j) (abs_nonneg _) (zero_le_one.trans hD))
    (by simpa only [sub_self] using hA.sub_const A0)
  have ht := (ht1.add ht2).add ht3
  simp only [add_zero] at ht
  apply ht.congr'
  filter_upwards [hg.eventually_ge_atTop 2,hn.eventually_ge_atTop 2] with j hgj hnj
  rw [density_normalized P G _ _ hgj hnj _ (fun i => (hR j i).1)]
  have hcp := two_cap_value_product P G L0 (Rs j) (hR j) x0 ⟨hx0.1.le,hx0.2.le⟩
  have hc0 := CapFunctional.actual_single_cap_is_planar P G (Rs j 0) (hR j 0).1 x0 ⟨hx0.1.le,hx0.2⟩
  have hc1 := CapFunctional.actual_single_cap_is_planar P G (Rs j 1) (hR j 1).1 x0 ⟨hx0.1.le,hx0.2⟩
  rw [←singleton_cap_value P G (Rs j 0) x0] at hc0
  rw [←singleton_cap_value P G (Rs j 1) x0] at hc1
  have hC : C j=(planarCapSeries P G (Rs j 0) x0).re*(planarCapSeries P G (Rs j 1) x0).re := by
    rw [show C j=capProductValue P G 2 (fun _ => 1) (fun i _ => Rs j i) x0 from rfl,hcp,hc0,hc1]
  change _=A j*B j*N j-limitingDensity P G lam (Rs j)
  rw [←show A0*B0 j*C j=limitingDensity P G lam (Rs j) from by
    rw [hC];unfold B0 limitingDensity positivePlanarDensity A0;rw [Fin.prod_univ_two];ring]
  ring

end WP.V5.Stage1.TwoPlanarCaps
