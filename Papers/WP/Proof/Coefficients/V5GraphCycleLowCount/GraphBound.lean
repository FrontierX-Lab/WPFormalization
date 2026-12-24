import Papers.WP.Proof.Coefficients.V5GraphCycleLowCount.GraphToCycle

set_option maxHeartbeats 6000000
noncomputable section
namespace WP.V5.CoefficientsVolume.GraphCycleLowCount
open SimpleGraph Finset Matrix

lemma graph_positive_count_nontrivial {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (u : ℝ) (hu : 0≤u) :
    (positiveMatrixEigenvalueCount (G.isHermitian_lapMatrix ℝ) u:ℝ)≤
      2*(Fintype.card V:ℝ)*Real.sqrt u := by
  classical
  obtain ⟨T,hTG,hT⟩ := hG.exists_isTree_le
  obtain ⟨r,p,_hcover,hc⟩ := tree_contour_exists T hT
  have hlen := contour_length p hc hT
  have hpos : 0<p.length := by
    have hh : 1<Fintype.card V := Fintype.one_lt_card
    omega
  have : NeZero p.length := ⟨hpos.ne'⟩
  have hcomp := graph_to_contour_count G T hTG hG hT p hc u hu
  have hcompR : (positiveMatrixEigenvalueCount (G.isHermitian_lapMatrix ℝ) u:ℝ)≤
      positiveMatrixEigenvalueCount (cycleLaplacian_posSemidef p.length).isHermitian (2*u) := by
    exact_mod_cast hcomp
  have hb := hcompR.trans (cycle_positive_matrix_count_bound p.length (2*u) (by positivity))
  have hml : (p.length:ℝ)≤2*(Fintype.card V:ℝ) := by
    rw [hlen]
    exact_mod_cast Nat.mul_le_mul_left 2 (Nat.sub_le (Fintype.card V) 1)
  have htwo : Real.sqrt 2≤2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2),Real.sqrt_nonneg 2]
  have hs : Real.sqrt (2*u)≤2*Real.sqrt u := by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
    exact mul_le_mul_of_nonneg_right htwo (Real.sqrt_nonneg u)
  calc
    _≤(p.length:ℝ)*Real.sqrt (2*u)/2 := hb
    _≤(2*(Fintype.card V:ℝ))*(2*Real.sqrt u)/2 :=
      div_le_div_of_nonneg_right (mul_le_mul hml hs (Real.sqrt_nonneg _) (by positivity)) (by norm_num)
    _=_ := by ring

lemma graph_positive_count_subsingleton {V : Type*} [Fintype V] [DecidableEq V] [Subsingleton V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (u : ℝ) (hu : 0≤u) :
    positiveMatrixEigenvalueCount (G.isHermitian_lapMatrix ℝ) u=0 := by
  classical
  have hh := matrix_low_count_eq_positive_add_zero (G.posSemidef_lapMatrix ℝ) u hu
  rw [graph_zero_count_one G hG] at hh
  have hN : Fintype.card V≤1 := Fintype.card_le_one_iff_subsingleton.mpr inferInstance
  have hc : (univ.filter (fun i : V => (G.isHermitian_lapMatrix ℝ).eigenvalues i≤u)).card≤1 :=
    (card_filter_le _ _).trans (by simpa only [card_univ] using hN)
  omega

end WP.V5.CoefficientsVolume.GraphCycleLowCount
