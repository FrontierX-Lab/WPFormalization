import Papers.WP.Proof.RandomGeometry.V5Dense.DenseCapStarWeights

/-! The actual ordered disjoint contribution to the factorial moments in P.1. -/

noncomputable section
set_option autoImplicit false

universe u v w z

namespace WP.V5.DenseCapCount

open Set Filter MeasureTheory WP.External WP.RandomGeometry WP.V5.DenseGeometry
open WP.V5.DenseShifts WP.V5.DenseScales WP.V5.EndpointWaists
open scoped ENNReal Topology

/-- Feasible cusp allocations for a finite family of score and mark windows. -/
abbrev CapStarAllocation (g n r : ℕ) (a b : Fin r → ℝ) :=
  (i : Fin r) → ↥(capScoreMarkIndices g n (Ioc (a i) (b i)))

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (T : MulticurveTopology.{u, v, w, z} G H)
  (MI : MirzakhaniIntegration G H T)

/-- Sum of actual same-sample WP integrals over the ordered disjoint planar
orbits, with each cap tested in its own original score and mark window. -/
def disjointCapRectangleMoment (g n r : ℕ) (s t a b : Fin r → ℝ) : ℝ :=
  ∑ j : CapStarAllocation g n r a b,
    (∫⁻ X : G.Moduli g n (fun _ => 0),
      generalPlanarStarWindowSum T g n r (fun i => (j i).val+2)
        (pantsWindowTest (capStarScoreWindow P g n r (fun i => (j i).val) s t)) X
      ∂wpProbability G g n).toReal

private theorem cap_star_mark_sum (P : PsiTheory) (g n r : ℕ)
    (s t a b : Fin r → ℝ) :
    (∑ j : CapStarAllocation g n r a b, ∏ i,
      (t i ^ 2-s i ^ 2) * denseCapMarkWeight P (primitiveSaddleX g n) (j i).val) =
      ∏ i, (t i ^ 2-s i ^ 2) * capScoreMarkMass P g n (Ioc (a i) (b i)) := by
  classical
  let q (i : Fin r) (j : ↥(capScoreMarkIndices g n (Ioc (a i) (b i)))) : ℝ :=
    (t i ^ 2-s i ^ 2) * denseCapMarkWeight P (primitiveSaddleX g n) j.val
  have he : (∑ j : CapStarAllocation g n r a b, ∏ i, q i (j i)) = ∏ i, ∑ j, q i j :=
    (Fintype.prod_sum q).symm
  calc
    _ = ∏ i, ∑ j, q i j := he
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      dsimp only [q]
      rw [← Finset.mul_sum]
      congr 1
      unfold capScoreMarkMass
      exact Finset.sum_coe_sort _ _

private theorem capScoreMarkIndices_mark {g n j : ℕ} (marks : Set ℝ)
    (h : j ∈ capScoreMarkIndices g n marks) : capMark g n (j+2) ∈ marks := by
  classical
  exact (Finset.mem_filter.mp h).2

set_option maxHeartbeats 1800000 in
-- Bound the finite factorization on the actual WP source and sum over all moving marks.
include MI in
/-- The original WP ordered disjoint factorial block asymptotically
factors into the product of its distinct cap-window intensities. This is
the complete disjoint contribution of P.1, with every fixed number of slots. -/
theorem original_ordered_disjoint_cap_factorial_block_tendsto (n : ℕ → ℕ) (hn : DenseGrowth n)
    (hsub : Tendsto (fun g => (n g : ℝ) / (g : ℝ)^3) atTop (𝓝 0))
    (r : ℕ) (s t a b : Fin (r+1) → ℝ)
    (hs : ∀ i, 0 ≤ s i) (hst : ∀ i, s i ≤ t i)
    (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i < b i) :
    Tendsto (fun g => disjointCapRectangleMoment T g (n g) (r+1) s t a b) atTop
      (𝓝 (∏ i, (t i ^ 2-s i ^ 2) * (capMarkGammaLaw : Measure ℝ).real (Ioc (a i) (b i)))) := by
  classical
  let p := fun i => t i ^ 2-s i ^ 2
  let B := ∏ i, p i
  let W := fun g => ∏ i, p i * capScoreMarkMass P g (n g) (Ioc (a i) (b i))
  have hpos (i) : 0 ≤ p i := sub_nonneg.mpr (pow_le_pow_left₀ (hs i) (hst i) 2)
  have hB : 0 ≤ B := Finset.prod_nonneg fun i _ => hpos i
  have hW := tendsto_finsetProd (s:=Finset.univ) (fun i _ =>
    (denseCap_markMass_interval_tendsto P n hn (a i) (b i) (ha i) (hab i)).const_mul (p i))
  have hdiff :
      Tendsto (fun g => disjointCapRectangleMoment T g (n g) (r+1) s t a b - W g)
        atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    let e := min 1 (δ/(4*(1+B)))
    have he : 0 < e := lt_min zero_lt_one (div_pos hδ (by positivity))
    have he₁ : e ≤ 1 := min_le_left _ _
    have heδ : e ≤ δ/(4*(1+B)) := min_le_right _ _
    let U := ∑ i, t i
    let M := ∑ i, b i
    let C := ((r+1 : ℕ) : ℝ)*(1+M)
    let L := fun g => U*M/(denseEpsilon g (n g)*denseS P g (n g))
    have hL := subcubic_physical_waist_zero P n hn hsub U M
    have ht (i) : 0 ≤ t i := (hs i).trans (hst i)
    have hb (i) : 0 ≤ b i := (ha i).trans (hab i).le
    have htU (i) : t i ≤ U := Finset.single_le_sum (fun j _ => ht j) (Finset.mem_univ i)
    have hbM (i) : b i ≤ M := Finset.single_le_sum (fun j _ => hb j) (Finset.mem_univ i)
    have hU₀ : 0 ≤ U := Finset.sum_nonneg fun i _ => ht i
    have hM₀ : 0 ≤ M := Finset.sum_nonneg fun i _ => hb i
    have hE : Tendsto (fun g => Real.exp (((r+1 : ℕ):ℝ)*L g)) atTop (𝓝 1) := by
      simpa only [Function.comp_def, mul_zero, Real.exp_zero] using
        Real.continuous_exp.continuousAt.tendsto.comp (hL.const_mul (((r+1 : ℕ):ℝ)))
    filter_upwards [dense_window_data n hn C, eventually_ge_atTop (2 : ℕ),
        dense_cap_star_prefactor_uniform P n hn r C e he,
        (hE.eventually_lt_const (show 1 < 1+e by linarith)).mono (fun _ ht => ht.le)]
      with g hdata hg hp hE'
    let x := primitiveSaddleX g (n g)
    let ε := denseEpsilon g (n g)
    let S := denseS P g (n g)
    obtain ⟨hgn, hn₂, hε, _, hshift⟩ := hdata
    have hpa := dense_parameters_positive P g (n g) hgn hn₂
    have hS : 0 < S := hpa.2.2.2.2
    have hε₁ : ε ≤ 1 := sub_le_self _ (div_nonneg hpa.1.1.le Analysis.xCritical_pos_parameter.le)
    let Typ := CapStarAllocation g (n g) (r+1) a b
    let w : Typ → ℝ := fun j => ∏ i, p i * denseCapMarkWeight P x (j i).val
    let Z : Typ → ℝ := fun j =>
      (∫⁻ X : G.Moduli g (n g) (fun _ => 0),
        generalPlanarStarWindowSum T g (n g) (r+1) (fun i => (j i).val+2)
          (pantsWindowTest (capStarScoreWindow P g (n g) (r+1) (fun i => (j i).val) s t))
          X ∂wpProbability G g (n g)).toReal
    have hull (j : Typ) : (1-e)*w j ≤ Z j ∧ Z j ≤ (1+e)^2*w j := by
      let k := fun i => (j i).val+2
      let K := ∑ i, k i
      let J := capStarScoreWindow P g (n g) (r+1) (fun i => (j i).val) s t
      have hk (i) : 2 ≤ k i := by dsimp only [k]; omega
      have hrK : r+1 ≤ K := by
        calc
          _ = ∑ _i : Fin (r+1), (1:ℕ) := by simp
          _ ≤ K := Finset.sum_le_sum (fun i _ => by have := hk i; omega)
      have hmark (i) : ε * (((k i):ℝ)-1) ≤ M := by
        have hi := capScoreMarkIndices_mark (Ioc (a i) (b i)) (j i).property
        exact (show ε*((k i:ℝ)-1) ≤ b i from hi.2).trans (hbM i)
      have hK : (K : ℝ) ≤ C/ε := by
        change ((∑ i, k i : ℕ) : ℝ) ≤ C/ε
        rw [Nat.cast_sum]
        calc
          _ ≤ ∑ _i : Fin (r+1), (1+M)/ε := by
            apply Finset.sum_le_sum
            intro i _
            exact (le_div_iff₀ hε).mpr (by nlinarith only [hmark i,hε₁])
          _ = _ := by dsimp only [C]; simp [mul_div_assoc]
      have hKn : K ≤ n g := (hshift K hK).trans (Nat.sub_le _ _)
      have hroot : 1 ≤ n g-K + (r+1) := by omega
      have hLij (i) : capScoreRadius P g (n g) (k i) (t i) ≤ L g := by
        have hi : 0 ≤ (k i : ℝ) -1 := by
          have := show (2:ℝ) ≤ (k i : ℝ) by exact_mod_cast hk i
          linarith
        have hw := (le_div_iff₀ hε).mpr (by simpa only [mul_comm] using hmark i)
        change t i*((k i:ℝ)-1)/S ≤ U*M/(ε*S)
        calc
          _ ≤ U*(M/ε)/S := div_le_div_of_nonneg_right (mul_le_mul
            (htU i) hw hi hU₀) hS.le
          _ = _ := by ring
      have hJ (i) : J i ⊆ Icc 0 (L g) := by
        intro d hd
        have hk' : (2:ℝ) ≤ (k i : ℝ) := by exact_mod_cast hk i
        have hh : 0 ≤ capScoreRadius P g (n g) (k i) (s i) :=
          div_nonneg (mul_nonneg (hs i) (by linarith)) hS.le
        exact ⟨hh.trans hd.1.le,hd.2.trans (hLij i)⟩
      have hmeas (i) : MeasurableSet (J i) := measurableSet_Ioc
      have hz : Z j = generalPlanarStarWindowCut P g (n g) (r+1) k J :=
        generalPlanarStar_windows_moment_toReal G H T MI k hg hk (by
          intro h
          have eq := congrArg Prod.snd h
          simp only at eq
          omega) J hmeas (fun i d hd => (hJ i hd).1)
      have hbase := cap_star_score_base_eq P g (n g) r (fun i => (j i).val) hg hKn s t hst
      have hVol := general_planar_star_window_cut_bounds P g (n g) (r+1) k
        hgn (by omega) hroot hk J hmeas (L g) hJ
      have hFac := abs_le.mp (hp K hrK hKn hK)
      have hw : 0 ≤ w j := Finset.prod_nonneg fun i _ => mul_nonneg (hpos i)
        (denseCapMarkWeight_nonneg P ⟨hpa.1.1.le,hpa.1.2⟩ (j i).val)
      have hL₀ : 0 ≤ L g := div_nonneg (mul_nonneg hU₀ hM₀) (mul_nonneg hε.le hS.le)
      have hec := (cap_star_boundary_correction_le P G (r+1) k hk (L g) hL₀).trans hE'
      let F := denseCapLabelFactor (n g) K r * shiftedRatio P g (n g) (K-(r+1))
      change generalPlanarStarWindowBase P g (n g) (r+1) k J = F*w j at hbase
      have hF₁ : 1-e ≤ F := by linarith [hFac.1]
      have hF₂ : F ≤ 1+e := by linarith [hFac.2]
      have hF₀ : 0 ≤ F := (sub_nonneg.mpr he₁).trans hF₁
      rw [hbase] at hVol
      rw [hz]
      refine ⟨(mul_le_mul_of_nonneg_right hF₁ hw).trans hVol.1, hVol.2.trans ?_⟩
      calc
        _ ≤ (1+e)*(F*w j) := mul_le_mul_of_nonneg_right hec (mul_nonneg hF₀ hw)
        _ ≤ (1+e)*((1+e)*w j) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hF₂ hw) (by positivity)
        _ = _ := by ring
    have hwSum : (∑ j : Typ, w j) = W g := cap_star_mark_sum P g (n g) (r+1) s t a b
    have hlow := Finset.sum_le_sum (s:=(Finset.univ : Finset Typ))
      (fun j _ => (hull j).1)
    have hupp := Finset.sum_le_sum (s:=(Finset.univ : Finset Typ))
      (fun j _ => (hull j).2)
    rw [← Finset.mul_sum, hwSum] at hlow hupp
    have hW₀ : 0 ≤ W g := Finset.prod_nonneg fun i _ => mul_nonneg (hpos i)
      (capScoreMarkMass_nonneg_le_one P hgn hn₂ _).1
    have hWB : W g ≤ B := Finset.prod_le_prod₀
      (fun i _ => mul_nonneg (hpos i) (capScoreMarkMass_nonneg_le_one P hgn hn₂ _).1)
      (fun i _ => mul_le_of_le_one_right (hpos i)
        (capScoreMarkMass_nonneg_le_one P hgn hn₂ _).2)
    have hδ' : 3*e*B < δ := by
      have hh := (le_div_iff₀ (show 0 < 4*(1+B) by positivity)).mp heδ
      nlinarith [mul_nonneg he.le hB]
    have hL' : e*W g ≤ 3*e*B := by nlinarith [mul_le_mul_of_nonneg_left hWB he.le]
    have hU' : ((1+e)^2-1)*W g ≤ 3*e*B := by
      have hk : (1+e)^2-1 ≤ 3*e := by nlinarith [mul_nonneg he.le (sub_nonneg.mpr he₁)]
      exact (mul_le_mul_of_nonneg_right hk hW₀).trans (mul_le_mul_of_nonneg_left hWB (by positivity))
    rw [Real.dist_eq, sub_zero, abs_lt]
    change -δ < (∑ j : Typ, Z j) - W g ∧ (∑ j : Typ, Z j) - W g < δ
    constructor <;> linarith
  simpa only [W, p, Function.comp_def, sub_add_cancel, zero_add] using hdiff.add hW

end WP.V5.DenseCapCount
