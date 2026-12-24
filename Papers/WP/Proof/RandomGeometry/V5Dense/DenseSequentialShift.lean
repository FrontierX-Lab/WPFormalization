import Papers.WP.Proof.RandomGeometry.V5Dense.DenseEndpointVariance
import Papers.WP.Proof.Statements.CuspLocalLimit

noncomputable section
set_option autoImplicit false
namespace WP.V5.DenseShifts
open Set Filter WP.RandomGeometry WP.V5.DenseGeometry WP.V5.DenseCapCount
open scoped Topology

/-- Actual model standard deviation at the integer saddle. -/
def standardDeviation (g n : ℕ) : ℝ :=
  Real.sqrt ((complexity g 1 : ℝ)*euler Psi (primitiveSaddleX g n))

/-- Exact normalized ACTUAL coefficient shift; no limiting value is supplied. -/
def shiftedRatio (P : PsiTheory) (g n u : ℕ) : ℝ :=
  realCoeff (iteratedDeriv 1 (Phi P g)) (n-1-u) /
    (primitiveSaddleX g n ^ u * realCoeff (iteratedDeriv 1 (Phi P g)) (n-1))

theorem standardDeviation_pos (g n : ℕ) (hg : 1 ≤ g) (hn : 2 ≤ n) :
    0 < standardDeviation g n := by
  have hx := general_planar_saddle_mem g n hg hn
  have hgR : (1 : ℝ) ≤ g := by exact_mod_cast hg
  unfold standardDeviation
  apply Real.sqrt_pos.mpr
  rw [primitive_complexity g hg]
  exact mul_pos (by linarith) (mul_pos hx.1 (Analysis.Psi_deriv_pos_interior _ ⟨hx.1.le,hx.2⟩))

theorem shiftedRatio_eq_mass_ratio (P : PsiTheory) (g n u : ℕ)
    (hg : 1 ≤ g) (hn : 2 ≤ n) (hu : u ≤ n-1) :
    shiftedRatio P g n u =
      (standardDeviation g n*cuspMass P g 1 (n-1-u) (primitiveSaddleX g n)) /
        (standardDeviation g n*cuspMass P g 1 (n-1) (primitiveSaddleX g n)) := by
  have hx := (general_planar_saddle_mem g n hg hn).1
  have hs : Stable g 1 := by unfold Stable;omega
  have hF := markedF_positive_cusp_weight P g 1 (by norm_num) hs _
    ⟨hx.le,(general_planar_saddle_mem g n hg hn).2⟩
  have hσ := standardDeviation_pos g n hg hn
  have hf : 0 < realCoeff (iteratedDeriv 1 (Phi P g)) (n-1) := by
    rw [marked_one_realCoeff_volume,Nat.sub_add_cancel (show 1 ≤ n by omega)]
    exact div_pos (diagonal_volume_pos_nonempty P g n (by omega) (by unfold Stable;omega)) (by positivity)
  have hpow : primitiveSaddleX g n ^ (n-1) =
      primitiveSaddleX g n ^ (n-1-u)*primitiveSaddleX g n ^ u := by
    rw [← pow_add,Nat.sub_add_cancel hu]
  unfold shiftedRatio cuspMass
  rw [hpow]
  field_simp [hx.ne',hF.ne',hσ.ne',hf.ne']

/-- Sequential local coefficient ratio at the ACTUAL model center. The
normal standardized-shift hypothesis will be discharged for all u<=C/eps
in the following uniform theorem; no exact coefficient-law mean is used. -/
theorem shiftedRatio_tendsto_one (P : PsiTheory) (gs ns us : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop) (hn : Tendsto ns atTop atTop)
    (hgp : ∀ j, 1 ≤ gs j) (hnp : ∀ j, 2 ≤ ns j)
    (hu : ∀ j, us j ≤ ns j-1)
    (hstd : Tendsto (fun j => (us j : ℝ)/standardDeviation (gs j) (ns j)) atTop (𝓝 0)) :
    Tendsto (fun j => shiftedRatio P (gs j) (ns j) (us j)) atTop (𝓝 1) := by
  let xs := fun j => primitiveSaddleX (gs j) (ns j)
  let ms := fun j => ns j-1
  have hx : ∀ j, xs j ∈ Ioo (0 : ℝ) xCritical :=
    fun j => general_planar_saddle_mem _ _ (hgp j) (hnp j)
  have hmnat : Tendsto ms atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [hn.eventually_ge_atTop (b+1)] with j hj
    dsimp only [ms]
    omega
  have hmreal : Tendsto (fun j => (ms j : ℝ)) atTop atTop := tendsto_natCast_atTop_iff.mpr hmnat
  have hmu : Tendsto (fun j => (complexity (gs j) 1 : ℝ)*Psi (xs j)) atTop atTop := by
    apply hmreal.congr'
    exact Eventually.of_forall (fun j => exact_saddle_center _ _ (hgp j) (hnp j))
  have hcenter : Tendsto (fun j => ((ms j : ℝ)-(complexity (gs j) 1 : ℝ)*Psi (xs j)) /
      Real.sqrt ((complexity (gs j) 1 : ℝ)*euler Psi (xs j))) atTop (𝓝 0) := by
    have he : (fun j => ((ms j : ℝ)-(complexity (gs j) 1 : ℝ)*Psi (xs j)) /
      Real.sqrt ((complexity (gs j) 1 : ℝ)*euler Psi (xs j))) = fun _ => (0 : ℝ) := by
      funext j
      rw [show (ms j : ℝ) = (complexity (gs j) 1 : ℝ)*Psi (xs j) from
        exact_saddle_center _ _ (hgp j) (hnp j),sub_self,zero_div]
    rw [he]
    exact tendsto_const_nhds
  have hshiftstd : Tendsto (fun j => (((ms j-us j : ℕ) : ℝ)-
      (complexity (gs j) 1 : ℝ)*Psi (xs j)) /
      Real.sqrt ((complexity (gs j) 1 : ℝ)*euler Psi (xs j))) atTop (𝓝 0) := by
    have ht := hstd.neg
    simp only [neg_zero] at ht
    apply ht.congr'
    exact Eventually.of_forall (fun j => by
      have huj : us j ≤ ms j := hu j
      change -((us j : ℝ)/standardDeviation (gs j) (ns j)) =
        (((ms j-us j : ℕ) : ℝ)-(complexity (gs j) 1 : ℝ)*Psi (xs j)) /
          Real.sqrt ((complexity (gs j) 1 : ℝ)*euler Psi (xs j))
      rw [Nat.cast_sub huj,show (ms j : ℝ) = (complexity (gs j) 1 : ℝ)*Psi (xs j) from
        exact_saddle_center _ _ (hgp j) (hnp j)]
      change -((us j : ℝ)/standardDeviation (gs j) (ns j)) = _
      dsimp only [standardDeviation,xs]
      ring)
  have hbase := cusp_local_limit P 1 (by norm_num) gs xs ms 0 hg hx hmu hcenter
  have hnum := cusp_local_limit P 1 (by norm_num) gs xs (fun j => ms j-us j) 0 hg hx hmu hshiftstd
  simp only [zero_pow (by norm_num : 2 ≠ 0),neg_zero,zero_div,Real.exp_zero] at hbase hnum
  have ha : (1 : ℝ)/Real.sqrt (2*Real.pi) ≠ 0 := by positivity
  have hratio := hnum.div hbase ha
  rw [div_self ha] at hratio
  apply hratio.congr'
  exact Eventually.of_forall (fun j => (shiftedRatio_eq_mass_ratio P _ _ _ (hgp j) (hnp j) (hu j)).symm)

#print axioms standardDeviation
#print axioms shiftedRatio
#print axioms standardDeviation_pos
#print axioms shiftedRatio_eq_mass_ratio
#print axioms shiftedRatio_tendsto_one
end WP.V5.DenseShifts
