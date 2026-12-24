import Papers.WP.Proof.Coefficients.V5BoundaryGraphCoefficient.ParentSaddle

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Set
namespace WP.V5.Stage1.OneCarrierGraph
open WP.RandomGeometry WP.Analysis

/-- A positive COMPACT n/g interval produces one genuinely interior compact
interval for the ACTUAL parent saddle, before all genera and cusp counts.
The lower endpoint and n>=2 are derived, not supplied as new premises. -/
theorem uniform_positive_density_parent_compact (ell U : ℝ) (hell : 0 < ell) (hLU : ell ≤ U) :
    ∃ (a b : ℝ) (N : ℕ), 2 ≤ N ∧ 0 < a ∧ a ≤ b ∧ b < xCritical ∧
      ∀ g n : ℕ, N ≤ g → (n : ℝ)/(g : ℝ) ∈ Icc ell U →
        2 ≤ n ∧ primitiveSaddleX g n ∈ Icc a b := by
  have hU : 0 < U := hell.trans_le hLU
  have hbSpec := physicalDensitySaddle_spec U hU
  let b := XR (densityY (2*U))
  have hb : b ∈ Ioo (0 : ℝ) xCritical := hbSpec.1
  have hPsiB : WP.Psi b=U := hbSpec.2
  obtain ⟨N,hN⟩ := exists_nat_ge (4/ell)
  have haSpec := physicalDensitySaddle_spec (ell/4) (by positivity)
  rw [show 2*(ell/4)=ell/2 by ring] at haSpec
  let a := XR (densityY (ell/2))
  have ha : a ∈ Ioo (0 : ℝ) xCritical := haSpec.1
  have hPsiA : WP.Psi a=ell/4 := haSpec.2
  refine ⟨a,max a b,max 2 N,le_max_left _ _,ha.1,le_max_left _ _,
    max_lt ha.2 hb.2,?_⟩
  intro g n hg hd
  have hg2 : 2 ≤ g := (le_max_left _ _).trans hg
  have hgR : (2 : ℝ) ≤ g := by exact_mod_cast hg2
  have hgp : (0 : ℝ) < g := by linarith
  have hden : 0 < 2*(g : ℝ)-1 := by linarith
  have hlo : ell*(g : ℝ) ≤ n := (le_div_iff₀ hgp).mp hd.1
  have hup : (n : ℝ) ≤ U*(g : ℝ) := (div_le_iff₀ hgp).mp hd.2
  have hrecip : 4/ell ≤ (g : ℝ) := hN.trans (by exact_mod_cast ((le_max_right _ _).trans hg))
  have hellg : 4 ≤ ell*(g : ℝ) := by
    have hh := (div_le_iff₀ hell).mp hrecip
    nlinarith
  have hn4 : 4 ≤ n := by exact_mod_cast (hellg.trans hlo)
  have hn2 : 2 ≤ n := by omega
  have hparent := WP.V5.Stage1.BoundaryGraph.literal_parent_saddle_spec g n (by omega) hn2
  have hlowPsi : ell/4 ≤ WP.Psi (primitiveSaddleX g n) := by
    by_contra hn
    have hlt : WP.Psi (primitiveSaddleX g n) < ell/4 := lt_of_not_ge hn
    have hm := mul_lt_mul_of_pos_left hlt hden
    nlinarith [hparent.2]
  have hax : a ≤ primitiveSaddleX g n := by
    by_contra hn
    have hlt : primitiveSaddleX g n<a := lt_of_not_ge hn
    have hm := Psi_strictMonoOn hparent.1 ha hlt
    rw [hPsiA] at hm
    exact not_lt_of_ge hlowPsi hm
  have hupperPsi : WP.Psi (primitiveSaddleX g n) ≤ U := by
    apply (mul_le_mul_iff_right₀ hden).mp
    nlinarith [hparent.2]
  have hxb : primitiveSaddleX g n ≤ b := by
    by_contra hn
    have hlt : b < primitiveSaddleX g n := lt_of_not_ge hn
    have hm := Psi_strictMonoOn hb hparent.1 hlt
    rw [hPsiB] at hm
    exact not_lt_of_ge hupperPsi hm
  exact ⟨hn2,hax,hxb.trans (le_max_right _ _)⟩

end WP.V5.Stage1.OneCarrierGraph
