import Papers.WP.Proof.Coefficients.V5CoefficientSaddleExtension.ActualMesh

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.CoefficientsVolume.SaddleExtension
open Set Filter WP.Coefficients WP.Task2.CoefficientsWindows
open scoped _root_.Topology

lemma normalized_log_comparison (P : PsiTheory) :
    ∃ C : ℝ,0<C ∧ ∀ g : ℕ,1≤g → ∀ k : ℕ,k≤3*g-2 →
      |logComparisonG P g k/(g:ℝ)-logDegreeProfile ((k:ℝ)/g)|≤C/Real.sqrt g := by
  obtain ⟨C,hC,hh⟩ := logarithmic_comparison P
  refine ⟨C,hC,?_⟩
  intro g hg k hk
  have hgp : 0<(g:ℝ) := by exact_mod_cast (show 0<g by omega)
  have hsp : 0<Real.sqrt g := Real.sqrt_pos.mpr hgp
  calc
    _ = |logComparisonG P g k-(g:ℝ)*logDegreeProfile ((k:ℝ)/g)|/(g:ℝ) := by
      have he : logComparisonG P g k/(g:ℝ)-logDegreeProfile ((k:ℝ)/g)=
          (logComparisonG P g k-(g:ℝ)*logDegreeProfile ((k:ℝ)/g))/(g:ℝ) := by field_simp
      rw [he,abs_div,abs_of_pos hgp]
    _ ≤ (C*Real.sqrt g)/(g:ℝ) := div_le_div_of_nonneg_right (hh g hg k hk) hgp.le
    _ = C/Real.sqrt g := by
      apply (div_eq_div_iff hgp.ne' hsp.ne').mpr
      rw [mul_assoc,←pow_two,Real.sq_sqrt hgp.le]

lemma mesh_error_of_cell (v : ℕ→ℝ) (F : ℝ→ℝ) (g k : ℕ) (α C : ℝ)
    (h0 : 0≤(g:ℝ)*α-k) (h1 : (g:ℝ)*α-k≤1)
    (he0 : |v k/(g:ℝ)-F ((k:ℝ)/g)|≤C)
    (he1 : |v (k+1)/(g:ℝ)-F ((k+1:ℕ)/g)|≤C) :
    |(1-((g:ℝ)*α-k))*v k/g+((g:ℝ)*α-k)*v (k+1)/g-F α|≤
      C+|F ((k:ℝ)/g)-F α|+|F ((k+1:ℕ)/g)-F α| := by
  let w : ℝ := (g:ℝ)*α-k
  have hw0 : 0≤w := h0
  have hw1 : w≤1 := h1
  have herr0 : |v k/(g:ℝ)-F α|≤C+|F ((k:ℝ)/g)-F α| := by
    calc _=|(v k/(g:ℝ)-F ((k:ℝ)/g))+(F ((k:ℝ)/g)-F α)| := by congr 1;ring
         _≤|v k/(g:ℝ)-F ((k:ℝ)/g)|+|F ((k:ℝ)/g)-F α| := abs_add_le _ _
         _≤_ := add_le_add he0 le_rfl
  have herr1 : |v (k+1)/(g:ℝ)-F α|≤C+|F ((k+1:ℕ)/g)-F α| := by
    calc _=|(v (k+1)/(g:ℝ)-F ((k+1:ℕ)/g))+(F ((k+1:ℕ)/g)-F α)| := by congr 1;ring
         _≤|v (k+1)/(g:ℝ)-F ((k+1:ℕ)/g)|+|F ((k+1:ℕ)/g)-F α| := abs_add_le _ _
         _≤_ := add_le_add he1 le_rfl
  calc
    _=|(1-w)*(v k/(g:ℝ)-F α)+w*(v (k+1)/(g:ℝ)-F α)| := by congr 1;dsimp only [w];ring
    _≤|(1-w)*(v k/(g:ℝ)-F α)|+|w*(v (k+1)/(g:ℝ)-F α)| := abs_add_le _ _
    _=(1-w)*|v k/(g:ℝ)-F α|+w*|v (k+1)/(g:ℝ)-F α| := by
      rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hw1),abs_of_nonneg hw0]
    _≤(1-w)*(C+|F ((k:ℝ)/g)-F α|)+w*(C+|F ((k+1:ℕ)/g)-F α|) :=
      add_le_add (mul_le_mul_of_nonneg_left herr0 (sub_nonneg.mpr hw1)) (mul_le_mul_of_nonneg_left herr1 hw0)
    _≤_ := by nlinarith only [abs_nonneg (F ((k:ℝ)/g)-F α),abs_nonneg (F ((k+1:ℕ)/g)-F α),hw0,hw1]

theorem linear_mesh_profile_limit_proof (P : PsiTheory) (α : ℝ) (hα : α∈Ioo 0 3) :
    Tendsto (fun g : ℕ => linearMeshProfile P g α) atTop (𝓝 (logDegreeProfile α)) := by
  let ks : ℕ→ℕ := fun g => ⌊(g:ℝ)*α⌋₊
  have hfloor : Tendsto (fun g : ℕ => (ks g:ℝ)/g) atTop (𝓝 α) := by
    simpa only [mul_comm,ks,Function.comp_def] using (tendsto_nat_floor_mul_div_atTop hα.1.le).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hsucc : Tendsto (fun g : ℕ => ((ks g+1:ℕ):ℝ)/g) atTop (𝓝 α) := by
    have hh := hfloor.add (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ))
    simpa only [Nat.cast_add,Nat.cast_one,add_div,add_zero] using hh
  have hvalid : ∀ᶠ g : ℕ in atTop,1≤g ∧ ks g+1≤3*g-2 := by
    have hh := hfloor.add (tendsto_const_div_atTop_nhds_zero_nat (3:ℝ))
    simp only [add_zero] at hh
    filter_upwards [hh.eventually (gt_mem_nhds hα.2),eventually_ge_atTop (1:ℕ)] with g hlt hg
    refine ⟨hg,?_⟩
    have hgp : 0<(g:ℝ) := by exact_mod_cast (show 0<g by omega)
    have hr : (ks g:ℝ)+3<3*(g:ℝ) := by
      have := (div_lt_iff₀ hgp).mp (show ((ks g:ℝ)+3)/g<3 by simpa only [add_div] using hlt)
      linarith only [this]
    have hn : ks g+3<3*g := by exact_mod_cast hr
    omega
  obtain ⟨C,hC,hmodel⟩ := normalized_log_comparison P
  have hF0 := ((logDegreeProfile_hasDerivAt α hα).continuousAt.tendsto.comp hfloor).sub_const (logDegreeProfile α)
  have hF1 := ((logDegreeProfile_hasDerivAt α hα).continuousAt.tendsto.comp hsucc).sub_const (logDegreeProfile α)
  have herr := ((Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_div_atTop C).add
    (hF0.abs.add hF1.abs)
  simp only [sub_self,abs_zero,add_zero] at herr
  have hbound : ∀ᶠ g : ℕ in atTop,|linearMeshProfile P g α-logDegreeProfile α|≤
      C/Real.sqrt g+|logDegreeProfile ((ks g:ℝ)/g)-logDegreeProfile α|+
        |logDegreeProfile (((ks g+1:ℕ):ℝ)/g)-logDegreeProfile α| := by
    filter_upwards [hvalid] with g hg
    have hkn : (ks g:ℝ)≤(g:ℝ)*α := Nat.floor_le (mul_nonneg (Nat.cast_nonneg g) hα.1.le)
    have hkn1 : (g:ℝ)*α<(ks g:ℝ)+1 := Nat.lt_floor_add_one _
    exact mesh_error_of_cell (logComparisonG P g) logDegreeProfile g (ks g) α (C/Real.sqrt g)
      (by linarith) (by linarith) (hmodel g hg.1 (ks g) (by omega)) (hmodel g hg.1 (ks g+1) hg.2)
  have hzero : Tendsto (fun g : ℕ => |linearMeshProfile P g α-logDegreeProfile α|) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) hbound (by simpa only [add_assoc,Function.comp_def] using herr)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hzero)

end WP.V5.CoefficientsVolume.SaddleExtension
