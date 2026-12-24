import Papers.WP.Proof.Critical.CutOrbitSummation

/-! Critical-range expectations include the zero-cusp parent. Its positive
mass follows from the actual proved critical volume lower bound; no new
closed positivity premise or desired expectation field is added. -/

noncomputable section
universe u v w z
namespace WP.V5.Stage1.CriticalRaw
open Set Filter MeasureTheory Finset WP.External WP.Critical
open scoped ENNReal

lemma cut_orbit_expectation_envelope_all_cusps {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) {H : HyperbolicCurveGeometry.{u,v,w} G}
    (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    (A L : ℝ) (hA : 0 < A) (hL : 0 ≤ L) :
    ∃ B : ℝ, 0 < B ∧ ∃ G₀ : ℕ, ∀ g : ℕ, G₀ ≤ g → ∀ n : ℕ,
      (n : ℝ) ≤ A*Real.sqrt g → ∀ k : ℕ, 1 ≤ k → ∀ o : T.Orbit g n k,
      (∫⁻ X, T.orbitSum o (cutLengthTest k L) X ∂(wpProbability G g n)) ≤
        ENNReal.ofReal (((B*L)^(2*k)*
          (∏ c : Fin (T.cut o).components,
            volumeModel P ((T.cut o).genus c) ((T.cut o).boundaryCount c))) /
              volumeModel P g n) := by
  obtain ⟨B,hB,hbound⟩ := cut_orbit_integral_envelope G T MI L hL
  obtain ⟨c,hc,G₁,hlower⟩ := WP.External.shenWu_volume_critical_lower P A hA
  refine ⟨B,hB,G₁+3,?_⟩
  intro g hg n hn k hk o
  have hs : Stable g n := by unfold Stable; omega
  have hh : 0 < (complexity g n : ℝ) := by
    exact_mod_cast (show 0 < complexity g n by unfold complexity; omega)
  have hΓ := Real.Gamma_pos_of_pos hh
  have hV : 0 < volumeModel P g n := by
    have hpos : 0 < c*(4*Real.pi^2)^(complexity g n-1)*
        Real.Gamma (complexity g n)/Real.sqrt (complexity g n) := by positivity
    exact hpos.trans_le (hlower g (by omega) n hn)
  have he := Geometry.cuspVolume_eq_volumeModel P G g n hs
  unfold cuspVolume wpVolume at he
  have hm : G.wpMeasure g n (fun _ => 0) Set.univ = ENNReal.ofReal (volumeModel P g n) := by
    rw [← he]
    exact (ENNReal.ofReal_toReal (G.finite_volume g n _ hs (by simp))).symm
  rw [wpProbability, lintegral_smul_measure, smul_eq_mul, hm]
  refine (mul_le_mul' le_rfl (hbound g n k (by omega) hk o)).trans_eq ?_
  rw [ENNReal.ofReal_div_of_pos hV, div_eq_mul_inv]
  exact mul_comm _ _

lemma cut_orbit_expectation_gamma_envelope_all_cusps {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) {H : HyperbolicCurveGeometry.{u,v,w} G}
    (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    (k Q : ℕ) (hk : 1 ≤ k) (hQ : 1 ≤ Q) (A L : ℝ) (hA : 0 < A) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∃ G₀ : ℕ, ∀ g : ℕ, G₀ ≤ g → ∀ n : ℕ,
      (n : ℝ) ≤ A*Real.sqrt g → ∀ o : T.Orbit g n k, (T.cut o).components = Q →
      (∫⁻ X, T.orbitSum o (cutLengthTest k L) X ∂(wpProbability G g n)) ≤
        ENNReal.ofReal (C*(∏ c : Fin (T.cut o).components,
          Real.Gamma (complexity ((T.cut o).genus c) ((T.cut o).boundaryCount c))) /
            Real.Gamma (complexity g n)) := by
  obtain ⟨B,hB,G₂,hE⟩ := cut_orbit_expectation_envelope_all_cusps G T MI A L hA hL
  obtain ⟨K,hK,G₁,hV⟩ := cut_volume_gamma_ratio P Q hQ A hA
  refine ⟨(1+(B*L)^(2*k))*K,by positivity,G₁+G₂+3,?_⟩
  intro g hg n hn o hcomponents
  have hb : ∀ c, 1 ≤ (T.cut o).boundaryCount c :=
    CutGraphData.boundaryCount_pos (T.cut o) hk (T.cut_connected o)
  have hvc := hV g (by omega) n hn
  rw [← hcomponents] at hvc
  specialize hvc (T.cut o).genus (T.cut o).boundaryCount hb (T.cut_stable o)
    (CutGraphData.sum_complexity (T.cut o) (T.cut_stable o) (T.cut_euler o))
  have hΓ : 0 ≤ (∏ c : Fin (T.cut o).components,
      Real.Gamma (complexity ((T.cut o).genus c) ((T.cut o).boundaryCount c))) /
        Real.Gamma (complexity g n) := by
    apply div_nonneg
    · apply prod_nonneg
      intro c _hc
      apply (Real.Gamma_pos_of_pos _).le
      have hs := T.cut_stable o c
      unfold Stable complexity at *
      exact_mod_cast (by omega : 0 < 2*(T.cut o).genus c+(T.cut o).boundaryCount c-2)
    · apply (Real.Gamma_pos_of_pos _).le
      have hh : 0 < complexity g n := by unfold complexity; omega
      exact_mod_cast hh
  refine (hE g (by omega) n hn k hk o).trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ = (B*L)^(2*k)*((∏ c : Fin (T.cut o).components,
        volumeModel P ((T.cut o).genus c) ((T.cut o).boundaryCount c))/volumeModel P g n) := by ring
    _ ≤ (B*L)^(2*k)*(K*(∏ c : Fin (T.cut o).components,
        Real.Gamma (complexity ((T.cut o).genus c) ((T.cut o).boundaryCount c))) /
          Real.Gamma (complexity g n)) := mul_le_mul_of_nonneg_left hvc (by positivity)
    _ ≤ _ := by
      have he := mul_le_mul_of_nonneg_right
        (show (B*L)^(2*k)*K ≤ (1+(B*L)^(2*k))*K by nlinarith) hΓ
      convert he using 1 <;> ring

end WP.V5.Stage1.CriticalRaw
