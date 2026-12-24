import Papers.WP.Proof.V5.ShortCurves.Proofs.MarkedGamma.Positivity

/-! The genuine normalized amplitudes on the compact parameter interval patch
only the finite genus prefix of the already proved unmarked relative error.
All constants are chosen before genus and parameter. -/

noncomputable section
namespace WP.V5.Stage1.ShortMarkedGamma
open Set Filter WP.TightSeparating
open scoped Topology

lemma unmarked_fixed_genus_prefactor_bounds (P : PsiTheory) (g : ℕ)
    (hs : Stable g 0) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ Y ∈ Icc (0 : ℝ) y₀,
      c ≤ Real.pi * normalized P g (List.replicate 0 0) Y / normalizedMarkedModel g 0 Y ∧
      Real.pi * normalized P g (List.replicate 0 0) Y / normalizedMarkedModel g 0 Y ≤ C := by
  let f : Icc (0 : ℝ) y₀ → ℝ := fun Y =>
    Real.pi * normalized P g (List.replicate 0 0) Y / normalizedMarkedModel g 0 Y
  have hcont : Continuous f := by
    exact (continuous_const.mul (normalized_continuous P g _)).div
      (normalizedMarkedModel_continuous_closed g 0)
      (fun Y => (normalizedMarkedModel_pos g 0 hs Y Y.property).ne')
  have hpos : ∀ Y, 0 < f Y := by
    intro Y
    exact div_pos (mul_pos Real.pi_pos
      (by simpa only [List.replicate_zero] using
        unmarked_normalized_pos P g (by unfold Stable at hs; omega) Y Y.property)) (normalizedMarkedModel_pos g 0 hs Y Y.property)
  obtain ⟨c,C,hc,hC,hbound⟩ := positive_continuous_parameter_bounds f hcont hpos
  exact ⟨c,C,hc,hC,fun Y hY => hbound ⟨Y,hY⟩⟩

lemma unmarked_model_relative_all_stable (P : PsiTheory) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ g : ℕ, Stable g 0 → ∀ Y ∈ Ico (0 : ℝ) y₀,
      c ≤ Real.pi * markedF P g 0 (XR Y) / markedModel g 0 Y ∧
      Real.pi * markedF P g 0 (XR Y) / markedModel g 0 Y ≤ C := by
  obtain ⟨B,hB,Gb,hlead⟩ := TightSeparating.unmarked_leading_relative_error P
  obtain ⟨N,hN⟩ := exists_nat_ge (2*B)
  let G := Gb+N+2
  have hfinite (i : Fin G) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ Y ∈ Icc (0 : ℝ) y₀, Stable i.val 0 →
        c ≤ Real.pi * normalized P i.val (List.replicate 0 0) Y / normalizedMarkedModel i.val 0 Y ∧
        Real.pi * normalized P i.val (List.replicate 0 0) Y / normalizedMarkedModel i.val 0 Y ≤ C := by
    by_cases hs : Stable i.val 0
    · obtain ⟨c,C,hc,hC,hbound⟩ := unmarked_fixed_genus_prefactor_bounds P i.val hs
      exact ⟨c,C,hc,hC,fun Y hY _ => hbound Y hY⟩
    · exact ⟨1,1,by norm_num,by norm_num,fun Y hY hh => (hs hh).elim⟩
  choose c C hc hC hfinite using hfinite
  let D : ℝ := 2 + ∑ i : Fin G, (c i)⁻¹
  let E : ℝ := 2 + ∑ i : Fin G, C i
  have hD2 : 2 ≤ D := by
    dsimp [D]
    exact le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => (inv_pos.mpr (hc i)).le))
  have hE2 : 2 ≤ E := by
    dsimp [E]
    exact le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => (hC i).le))
  have hD : 0 < D := by linarith
  have hE : 0 < E := by linarith
  refine ⟨D⁻¹,E,inv_pos.mpr hD,hE,?_⟩
  intro g hs Y hY
  have he : Real.pi * markedF P g 0 (XR Y) / markedModel g 0 Y =
      Real.pi * normalized P g (List.replicate 0 0) Y / normalizedMarkedModel g 0 Y := by
    simpa only [←mul_div_assoc] using congrArg (fun x : ℝ => Real.pi*x)
      (markedF_div_model_eq_normalized P g 0 hs Y hY)
  by_cases hg : G ≤ g
  · have hgR : 0 < (g : ℝ) := by
      exact_mod_cast (show 0 < g by dsimp [G] at hg; omega)
    have hlarge : (2*B) ≤ (g : ℝ) := hN.trans
      (by exact_mod_cast (show N ≤ g by dsimp [G] at hg; omega))
    have hsmall : B/(g : ℝ) ≤ 1/2 :=
      (div_le_iff₀ hgR).mpr (by linarith)
    have hb := hlead g (by dsimp [G] at hg; omega) Y hY
    have hhalf := abs_le.mp (hb.trans hsmall)
    have hDin : D⁻¹ ≤ 1/2 := by
      have hi := inv_anti₀ (by norm_num : (0 : ℝ) < 2) hD2
      norm_num at hi
      exact hi
    constructor <;> linarith
  · let i : Fin G := ⟨g,by omega⟩
    have hb := hfinite i Y ⟨hY.1,hY.2.le⟩ hs
    change c i ≤ Real.pi * normalized P g (List.replicate 0 0) Y / normalizedMarkedModel g 0 Y ∧
      Real.pi * normalized P g (List.replicate 0 0) Y / normalizedMarkedModel g 0 Y ≤ C i at hb
    have hci : (c i)⁻¹ ≤ D := by
      have hh := Finset.single_le_sum (fun j _ => (inv_pos.mpr (hc j)).le) (Finset.mem_univ i)
      dsimp [D]
      linarith
    have hci' : D⁻¹ ≤ c i := by
      have hh := inv_anti₀ (inv_pos.mpr (hc i)) hci
      simpa only [inv_inv] using hh
    have hCi : C i ≤ E := by
      have hh := Finset.single_le_sum (fun j _ => (hC j).le) (Finset.mem_univ i)
      dsimp [E]
      linarith
    rw [he]
    exact ⟨hci'.trans hb.1,hb.2.trans hCi⟩

lemma unmarked_model_sandwich_all_stable (P : PsiTheory) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ g : ℕ, Stable g 0 → ∀ Y ∈ Ico (0 : ℝ) y₀,
      c * markedModel g 0 Y ≤ markedF P g 0 (XR Y) ∧
      markedF P g 0 (XR Y) ≤ C * markedModel g 0 Y := by
  obtain ⟨c,C,hc,hC,hbound⟩ := unmarked_model_relative_all_stable P
  refine ⟨c/Real.pi,C/Real.pi,div_pos hc Real.pi_pos,div_pos hC Real.pi_pos,?_⟩
  intro g hs Y hY
  have hm := markedModel_pos_parameter g 0 hs Y hY
  have hb := hbound g hs Y hY
  have hlo := (le_div_iff₀ hm).mp hb.1
  have hhi := (div_le_iff₀ hm).mp hb.2
  constructor
  · rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ Real.pi_pos).mpr (by nlinarith)
  · rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ Real.pi_pos).mpr (by nlinarith)


end WP.V5.Stage1.ShortMarkedGamma
