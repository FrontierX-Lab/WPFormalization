import Papers.WP.Proof.Coefficients.V5VolumeFinalComponents.MarkedParent

set_option autoImplicit false
noncomputable section
namespace WP.V5.Stage1.EndpointRoot
open Set Filter WP.V5.CoefficientsVolume.FinalComponents
open scoped Topology

/-- The actual twice-marked root ratio for arbitrary diverging genus and
cusp counts at their actual parent saddle. The previous compact-density proof
uses its density hypothesis only to obtain n→∞; uniform actual prefactors and
the exact model saddle identity already hold throughout the subcritical range.
No ratio n/g or endpoint approach rate is assumed here. -/
theorem root_derivative_all_diverging (P : PsiTheory) (gs ns : ℕ→ℕ)
    (xs : ℕ→ℝ)
    (hg : Tendsto gs atTop atTop)
    (hn : Tendsto ns atTop atTop)
    (hx : ∀ᶠ j in atTop,xs j∈Ioo (0:ℝ) xCritical ∧
      (2*(gs j:ℝ)-1)*Psi (xs j)=(ns j:ℝ)-1) :
    Tendsto (fun j => ((iteratedDeriv 2 (Phi P (gs j)) (xs j)).re/
      (iteratedDeriv 1 (Phi P (gs j)) (xs j)).re)/((ns j:ℝ)/xs j)) atTop (𝓝 1) := by
  have hxco : ∀ᶠ j in atTop,xs j∈Ico (0:ℝ) xCritical := hx.mono (fun _ hj => ⟨hj.1.1.le,hj.1.2⟩)
  have h1 := actual_marked_prefactor_tendsto P 1 le_rfl gs hg xs hxco
  have h2 := actual_marked_prefactor_tendsto P 2 (by omega) gs hg xs hxco
  have hnR : Tendsto (fun j => (ns j : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp hn
  have hnratio : Tendsto (fun j => ((ns j:ℝ)-1)/(ns j:ℝ)) atTop (𝓝 1) := by
    have hh := (tendsto_const_nhds (x:=(1:ℝ))).sub (hnR.const_div_atTop (1:ℝ))
    simp only [sub_zero] at hh
    apply hh.congr'
    filter_upwards [hnR.eventually (eventually_gt_atTop (0:ℝ))] with j hj
    field_simp
  have hh := ((h2.div h1 (by norm_num : (1:ℝ)≠0)).mul (complexity_succ_ratio_tendsto gs hg)).mul hnratio
  simp only [div_self (by norm_num : (1:ℝ)≠0),one_mul] at hh
  apply hh.congr'
  filter_upwards [hx,hg.eventually_ge_atTop 2] with j hj hgj
  have hs : Stable (gs j) 1 := by unfold Stable;omega
  have hs2 : Stable (gs j) 2 := by unfold Stable;omega
  have hF := (markedF_positive_cusp_weight P (gs j) 1 le_rfl hs (xs j) ⟨hj.1.1.le,hj.1.2⟩).ne'
  have hY := (inverseY_branch (xs j) ⟨hj.1.1.le,hj.1.2⟩).1
  have hM1 := (markedModel_pos_parameter (gs j) 1 hs _ hY).ne'
  have hM2 := (markedModel_pos_parameter (gs j) 2 hs2 _ hY).ne'
  have he := model_parent_saddle_identity (gs j) (ns j) hgj (xs j) hj.1 hj.2
  calc
    _ = (markedF P (gs j) 2 (xs j)/markedF P (gs j) 1 (xs j))/((ns j:ℝ)/xs j) := by
      simp only [Pi.div_apply]
      have he' : Real.sqrt ((complexity (gs j) 1:ℝ)/(complexity (gs j) 1+1:ℕ))*
          (((ns j:ℝ)-1)/(ns j:ℝ))=
          (markedModel (gs j) 2 (inverseY (xs j))/markedModel (gs j) 1 (inverseY (xs j)))/((ns j:ℝ)/xs j) := by
        simpa only [mul_div_assoc] using he.symm
      rw [mul_assoc,he']
      field_simp [Real.pi_ne_zero,hM1,hM2,hF]
    _ = _ := rfl


end WP.V5.Stage1.EndpointRoot
