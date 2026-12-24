import Papers.WP.Proof.Intersection.V5Foundations.ActualPointEdgeStirling
/-! Strict increase and the true limit of the actual edge sequence imply
its sharp bound. Exact genus-one data complete the original source tuple. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsPointEdgeProof
open Set Filter
open scoped Topology

lemma point_edge_strict_mono (P : PsiTheory) : StrictMonoOn (pointEdge P) (Ici (1:ℕ)) := by
  apply strictMonoOn_of_lt_succ ordConnected_Ici
  intro g _hmax hg _hgs
  change 1 ≤ g at hg
  change pointEdge P g < pointEdge P (g+1)
  rw [pointEdge_step P g hg]
  have hp := point_edge_pos P g hg
  have hgR : (0:ℝ)<g := by exact_mod_cast (show 0<g by omega)
  have hf : (0:ℝ)<5/(36*(g:ℝ)*(g+1)) := by positivity
  nlinarith

lemma point_edge_limit (P : PsiTheory) : Tendsto (pointEdge P) atTop (𝓝 (1/Real.pi)) := by
  have ht (k : ℕ) (hk : 1 ≤ k) : Tendsto (fun n:ℕ => k*n) atTop atTop := by
    apply tendsto_atTop_mono (fun n : ℕ => by nlinarith : ∀ n, n ≤ k*n)
    exact tendsto_id
  have h6 := Stirling.tendsto_stirlingSeq_sqrt_pi.comp (ht 6 (by norm_num))
  have h3 := Stirling.tendsto_stirlingSeq_sqrt_pi.comp (ht 3 (by norm_num))
  have h2 := Stirling.tendsto_stirlingSeq_sqrt_pi.comp (ht 2 (by norm_num))
  have h1 := Stirling.tendsto_stirlingSeq_sqrt_pi
  have hlim := h6.div ((h3.mul h2).mul h1) (by positivity)
  have he : Real.sqrt Real.pi/(Real.sqrt Real.pi*Real.sqrt Real.pi*Real.sqrt Real.pi)=1/Real.pi := by
    rw [Real.mul_self_sqrt Real.pi_pos.le]
    field_simp
  rw [he] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop 1] with g hg
  exact (point_edge_stirling_exact P g hg).symm

lemma point_edge_lt_pi (P : PsiTheory) (g : ℕ) (hg : 1 ≤ g) :
    pointEdge P g < 1/Real.pi := by
  have hm := point_edge_strict_mono P
  have hnext : pointEdge P g < pointEdge P (g+1) := hm hg (show 1 ≤ g+1 by omega) (by omega)
  have hb : pointEdge P (g+1) ≤ 1/Real.pi := ge_of_tendsto (point_edge_limit P)
    ((eventually_ge_atTop (g+1)).mono (fun n hn => hm.monotoneOn (show 1 ≤ g+1 by omega) (show 1 ≤ n by omega) hn))
  exact hnext.trans_le hb

theorem primitive_point_edge_initial_data_proved (P : PsiTheory) :
    StrictMonoOn (pointEdge P) (Ici (1:ℕ)) ∧
    Tendsto (pointEdge P) atTop (𝓝 (1/Real.pi)) ∧
    (∀ g : ℕ, 1 ≤ g → pointEdge P g < 1/Real.pi) ∧
    (1/Real.pi:ℝ) < 8/25 ∧
    pureC P 1 [0,2] = 5/18 ∧ pureC P 1 [0,0,3] = 35/108 ∧
    pureC P 1 [0,0,2,2] = 25/81 := by
  refine ⟨point_edge_strict_mono P,point_edge_limit P,point_edge_lt_pi P,?_,point_edge_initial_values P⟩
  exact (div_lt_iff₀ Real.pi_pos).mpr (by nlinarith [Real.pi_gt_d2])

end WP.V5.FoundationsPointEdgeProof
