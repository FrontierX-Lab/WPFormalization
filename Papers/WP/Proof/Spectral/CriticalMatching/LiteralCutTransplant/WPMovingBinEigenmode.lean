import Papers.WP.Proof.Spectral.CriticalMatching.Complement.ActualProjectionError
import Papers.WP.Proof.Spectral.RawLowSpace.PositiveSpan

/-! The deterministic spectral step for the occupied-bin argument in
Appendix K.3, using the original positive eigenvalue measure and operator. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Stage1.LiteralCutTransplant

open Set MeasureTheory
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Spectral.FunnelSmallSpectrumProof WP.V5.Spectral.OriginalRayleigh
open WP.V5.Spectral.ActualLowFamily WP.V5.Spectral.RawLowSpace
open WP.V5.Stage1.CriticalMatching WP.V5.Stage1.CriticalProjection WP.V5.Stage1.CriticalComplement
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
  [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]

private theorem energySet_mono {s t : ℝ} (hst : s ≤ t) :
    energySet Γ hG s ⊆ energySet Γ hG t := by
  intro e he
  have h := (mem_energySet Γ hG s e).mp he
  exact (mem_energySet Γ hG t e).mpr ⟨h.1, h.2.1.trans hst, h.2.2⟩

/-- A bin with one actual point counted with its full multiplicity contains
one actual positive eigenvalue and its complex eigenspace has rank one. -/
theorem actual_bin_count_one_simple {s t : ℝ} (hst : s ≤ t)
    (hCount : ActualOperator.lowEnergyMeasure Γ hG {e | e.val ≤ t} =
      ActualOperator.lowEnergyMeasure Γ hG {e | e.val ≤ s} + 1) :
    ∃ e : ActualOperator.LowEnergy, 0 < e.val ∧ e.val ∈ Ioc s t ∧
      IsEigenvalue (ActualOperator.laplacian Γ hG) e.val ∧
      Module.finrank ℂ (eigenspace (ActualOperator.laplacian Γ hG) e.val) = 1 ∧
      (energySet Γ hG t) \ (energySet Γ hG s) = {e} := by
  classical
  let U := energySet Γ hG t
  let L := energySet Γ hG s
  let m (e : ActualOperator.LowEnergy) :=
    Module.finrank ℂ (eigenspace (ActualOperator.laplacian Γ hG) e.val)
  have hm (e : ActualOperator.LowEnergy) (he : e ∈ U) : 1 ≤ m e := by
    have he' := (mem_energySet Γ hG t e).mp he
    let : FiniteDimensional ℂ (eigenspace (ActualOperator.laplacian Γ hG) e.val) :=
      ActualOperator.finite_area_eigenspaces Γ hG e.val
    let : Nontrivial (eigenspace (ActualOperator.laplacian Γ hG) e.val) :=
      Submodule.nontrivial_iff_ne_bot.mpr he'.2.2
    exact Nat.succ_le_of_lt (Module.finrank_pos (R := ℂ))
  have hsum (b : ℝ) : ActualOperator.lowEnergyMeasure Γ hG {e | e.val ≤ b} =
      ((∑ e ∈ energySet Γ hG b, m e : ℕ) : ℝ≥0∞) := by
    let : ∀ e : ActualOperator.LowEnergy,
        FiniteDimensional ℂ (eigenspace (ActualOperator.laplacian Γ hG) e.val) :=
      fun e => ActualOperator.finite_area_eigenspaces Γ hG e.val
    rw [actualLowMeasure_window_finset_sum Γ hG b (energySet Γ hG b) (mem_energySet Γ hG b), Nat.cast_sum]
    simp only [m, extendedDimension_eq_finrank]
  rw [hsum, hsum, ← Nat.cast_one, ← Nat.cast_add] at hCount
  have hNat : (∑ e ∈ U, m e) = (∑ e ∈ L, m e) + 1 := by exact_mod_cast hCount
  have hLoss : (∑ e ∈ U \ L, m e) = 1 := by
    have hh := Finset.sum_sdiff (energySet_mono Γ hG hst) (f := m)
    change (∑ e ∈ U \ L, m e) + (∑ e ∈ L, m e) = (∑ e ∈ U, m e) at hh
    omega
  have hCard : (U \ L).card ≤ 1 := calc
    _ = ∑ _ ∈ U \ L, (1 : ℕ) := by simp
    _ ≤ ∑ e ∈ U \ L, m e :=
      Finset.sum_le_sum (fun e he => hm e (Finset.mem_sdiff.mp he).1)
    _ = 1 := hLoss
  have hNE : (U \ L).Nonempty := by
    by_contra h
    have he := Finset.not_nonempty_iff_eq_empty.mp h
    simp [he] at hLoss
  obtain ⟨e,he⟩ := hNE
  have hs : U \ L = {e} := by
    apply Finset.coe_injective
    simpa only [Finset.coe_singleton] using
      (Finset.card_le_one_iff_subsingleton.mp hCard).eq_singleton_of_mem he
  have heU := (mem_energySet Γ hG t e).mp (Finset.mem_sdiff.mp he).1
  have hes : s < e.val := by
    by_contra! h
    exact (Finset.mem_sdiff.mp he).2 ((mem_energySet Γ hG s e).mpr ⟨heU.1,h,heU.2.2⟩)
  exact ⟨e,heU.1,⟨hes,heU.2.1⟩,heU.2.2,by simpa only [hs,Finset.sum_singleton] using hLoss,hs⟩

/-- The true positive prefix strictly below the center of an actual
operator-domain trial can only carry mass controlled by its residual. -/
private theorem actual_lower_prefix_projection_error (l β b ζ : ℝ)
    [FiniteDimensional ℂ (actualWindowSpace Γ hG l)]
    (hb : 0 < b) (hβ : l+b ≤ β)
    (v : (ActualOperator.laplacian Γ hG).domain)
    (hres : ‖ActualOperator.laplacian Γ hG v - (β : ℂ) • (v : ActualPDE.L2Space Γ)‖ ≤ ζ) :
    ‖actualWindowProjection Γ hG l v‖ ≤ ζ/b := by
  classical
  let W := ActualPDE.L2Space Γ
  let A := ActualOperator.laplacian Γ hG
  let P := actualWindowProjection Γ hG l
  let u := domainVector Γ hG l
  let p : A.domain := ⟨P v,projection_in_operator_domain Γ hG l v⟩
  have hp : (p : W) ∈ Submodule.span ℂ (range (modeVector Γ hG l)) := by
    rw [original_mode_span_eq_window]
    exact projection_mem_window Γ hG l v
  obtain ⟨d,hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hp
  have hs : (∑ i, d i • u i) = p := by
    apply Subtype.ext
    simpa only [Submodule.coe_sum,Submodule.coe_smul,u,domainVector] using hd
  have hResidual : A p - (β : ℂ) • (p : W) =
      ((∑ i, (d i * ((modeEnergy Γ hG l i : ℂ) - (β : ℂ))) • u i : A.domain) : W) := by
    rw [←hs]
    change A.toFun (∑ i,d i • u i) - (β : ℂ) •
      ((∑ i,d i • u i : A.domain) : W) = _
    have hAu (i : ModeIndex Γ hG l) : A.toFun (u i) = (modeEnergy Γ hG l i : ℂ) • (u i : W) :=
      domainVector_eigen Γ hG l i
    simp only [map_sum,map_smul,hAu,smul_smul,Submodule.coe_sum,Submodule.coe_smul,
      Finset.smul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_sub,sub_smul,mul_comm (d i) (β : ℂ)]
  have hOrtho : Orthonormal ℂ (fun i => (u i : W)) := modeVector_orthonormal Γ hG l
  have hSquare : b^2 * ‖(p : W)‖^2 ≤ ‖A p - (β : ℂ) • (p : W)‖^2 := by
    have hMass (c : ModeIndex Γ hG l → ℂ) :
        ‖((∑ i, c i • u i : A.domain) : W)‖^2 = ∑ i, ‖c i‖^2 := by
      simpa only [Submodule.coe_sum,Submodule.coe_smul] using
        (actual_finite_orthonormal_mass Γ hG u hOrtho c)
    rw [hResidual,hMass,←hs,hMass,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hm := (modeEnergy_positive_le Γ hG l i).2
    have hAbs : b ≤ ‖(modeEnergy Γ hG l i : ℂ) - (β : ℂ)‖ := by
      rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (by linarith)]
      linarith
    rw [norm_mul,mul_pow,mul_comm (b^2)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.le hAbs 2) (sq_nonneg _)
  have hLe : b * ‖(p : W)‖ ≤ ‖A p - (β : ℂ) • (p : W)‖ :=
    (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp (by simpa only [mul_pow] using hSquare)
  have hComm : A p - (β : ℂ) • (p : W) = P (A v - (β : ℂ) • (v : W)) := by
    have h := actual_projection_commutes Γ hG l v
    change A p = P (A v) at h
    rw [h,map_sub,map_smul]
  apply (le_div_iff₀ hb).mpr
  rw [mul_comm]
  exact hLe.trans (by
    rw [hComm]
    exact (projection_apply_norm_le Γ hG l _).trans hres)

omit [IsFiniteMeasure (ActualPDE.surfaceArea Γ)] in
private theorem actualWindowSpace_mono {s t : ℝ} (hst : s ≤ t) :
    actualWindowSpace Γ hG s ≤ actualWindowSpace Γ hG t := by
  apply iSup_le
  intro e
  exact eigenspace_le_actualWindowSpace Γ hG t e.val e.property.1
    (e.property.2.trans hst)

private theorem actual_bin_projection_mem {s t : ℝ} (hst : s ≤ t)
    [FiniteDimensional ℂ (actualWindowSpace Γ hG s)]
    [FiniteDimensional ℂ (actualWindowSpace Γ hG t)]
    {e : ActualOperator.LowEnergy} (hes : s < e.val)
    (he : energySet Γ hG t \ energySet Γ hG s = {e}) (v : ActualPDE.L2Space Γ) :
    actualWindowProjection Γ hG t v - actualWindowProjection Γ hG s v ∈
      eigenspace (ActualOperator.laplacian Γ hG) e.val := by
  classical
  let W := ActualPDE.L2Space Γ
  let L := actualWindowSpace Γ hG s
  let U := actualWindowSpace Γ hG t
  let E := eigenspace (ActualOperator.laplacian Γ hG) e.val
  let p : W := actualWindowProjection Γ hG t v
  let q : W := actualWindowProjection Γ hG s v
  have hSub : U ≤ L ⊔ E := by
    rw [show U = actualWindowSpace Γ hG t from rfl,
      actualWindowSpace_eq_finset_sup Γ hG t (energySet Γ hG t) (mem_energySet Γ hG t)]
    apply Finset.sup_le
    intro f hf
    by_cases hL : f ∈ energySet Γ hG s
    · have h := (mem_energySet Γ hG s f).mp hL
      exact (eigenspace_le_actualWindowSpace Γ hG s f h.1 h.2.1).trans le_sup_left
    · have h' : f ∈ energySet Γ hG t \ energySet Γ hG s := Finset.mem_sdiff.mpr ⟨hf,hL⟩
      rw [he,Finset.mem_singleton] at h'
      subst f
      exact le_sup_right
  have hw : p-q ∈ U := U.sub_mem (projection_mem_window Γ hG t v)
    (actualWindowSpace_mono Γ hG hst (projection_mem_window Γ hG s v))
  obtain ⟨x,hx,y,hy,hxy⟩ := Submodule.mem_sup.mp (hSub hw)
  have hO : Submodule.IsOrtho L E := by
    rw [show L = actualWindowSpace Γ hG s from rfl,actualWindowSpace,Submodule.isOrtho_iSup_left]
    intro f
    exact partial_eigenspaces_orthogonal _ (source_formal_adjoint Γ hG) f.val.val e.val
      (ne_of_lt (f.property.2.trans_lt hes))
  have hWO : p-q ∈ Lᗮ := by
    have hP : v-p ∈ Lᗮ := Submodule.orthogonal_le (actualWindowSpace_mono Γ hG hst)
      (projection_complement_mem Γ hG t v)
    have hQ : v-q ∈ Lᗮ := projection_complement_mem Γ hG s v
    convert Lᗮ.sub_mem hQ hP using 1
    abel
  have hxO : x ∈ Lᗮ := by
    have h := Lᗮ.sub_mem hWO (hO.ge hy)
    rw [←hxy,add_sub_cancel_right] at h
    exact h
  have hx₀ : x=0 := inner_self_eq_zero.mp (L.inner_right_of_mem_orthogonal hx hxO)
  rw [hx₀,zero_add] at hxy
  exact hxy ▸ hy

/-- The actual spectral theorem step in K.3. Matching endpoint counts
makes an occupied bin rank one on the original surface. A normalized
operator-domain trial, separated from the bin ends by `b`, is within
`4*ζ/b` of a genuine normalized eigenvector in that bin. -/
theorem actual_bin_simple_localization
    (hnc : ¬IsCompact (univ : Set (ActualPDE.Surface Γ)))
    (s t β b ζ : ℝ) (ht : t < 1/4) (hb : 0 < b)
    (hβ : β ∈ Icc (max s 0 + b) (t-b)) (hSmall : 2*(ζ/b)<1)
    (hCount : ActualOperator.lowEnergyMeasure Γ hG {e | e.val ≤ t} =
      ActualOperator.lowEnergyMeasure Γ hG {e | e.val ≤ s} + 1)
    (v : (ActualOperator.laplacian Γ hG).domain) (hv : ‖(v : ActualPDE.L2Space Γ)‖=1)
    (hres : ‖ActualOperator.laplacian Γ hG v - (β : ℂ) • (v : ActualPDE.L2Space Γ)‖ ≤ ζ) :
    ∃ (e : ActualOperator.LowEnergy) (φ : ActualPDE.L2Space Γ),
      e.val ∈ Ioc s t ∧ 0 < e.val ∧
      φ ∈ eigenspace (ActualOperator.laplacian Γ hG) e.val ∧ ‖φ‖=1 ∧
      Module.finrank ℂ (eigenspace (ActualOperator.laplacian Γ hG) e.val) = 1 ∧
      ‖(v : ActualPDE.L2Space Γ)-φ‖ ≤ 4*(ζ/b) := by
  let : FiniteDimensional ℂ (actualWindowSpace Γ hG s) := actualWindowSpace_finite Γ hG s
  let : FiniteDimensional ℂ (actualWindowSpace Γ hG t) := actualWindowSpace_finite Γ hG t
  have hLower : s+b ≤ β := by
    have hm := le_max_left s (0:ℝ)
    linarith only [hβ.1,hm]
  have hUpper : β ∈ Icc b (t-b) :=
    ⟨by have hm := le_max_right s (0:ℝ); linarith only [hβ.1,hm],hβ.2⟩
  have hst : s ≤ t := by linarith only [hLower,hβ.2,hb]
  obtain ⟨e,hep,heBin,_,heRank,he⟩ := actual_bin_count_one_simple Γ hG hst hCount
  let W := ActualPDE.L2Space Γ
  let p := actualWindowProjection Γ hG t v
  let q := actualWindowProjection Γ hG s v
  let w : W := p-q
  have hW : w ∈ eigenspace (ActualOperator.laplacian Γ hG) e.val :=
    actual_bin_projection_mem Γ hG hst heBin.1 he v
  have hu : ‖(v : W)-p‖ ≤ ζ/b := actual_projection_state_error Γ hG t hnc ht β b ζ hb hUpper v hres
  have hl : ‖q‖ ≤ ζ/b := actual_lower_prefix_projection_error Γ hG s β b ζ hb hLower v hres
  have hClose : ‖(v : W)-w‖ ≤ 2*(ζ/b) := by
    have heq : (v : W)-w = ((v : W)-p)+q := by dsimp only [w]; abel
    rw [heq]
    exact (norm_add_le _ _).trans (by linarith only [hu,hl])
  have hN : 0 < ‖w‖ := by
    rw [norm_pos_iff]
    intro h
    rw [h,sub_zero,hv] at hClose
    exact hSmall.not_ge hClose
  let φ : W := ((‖w‖⁻¹ : ℝ) : ℂ) • w
  have hφ : ‖φ‖=1 := by
    rw [show φ = ((‖w‖⁻¹ : ℝ) : ℂ) • w from rfl,norm_smul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hN),inv_mul_cancel₀ hN.ne']
  have hNormalize : ‖w-φ‖ ≤ ‖(v : W)-w‖ := by
    have he : w-φ = (1-((‖w‖⁻¹ : ℝ) : ℂ)) • w := by
      dsimp only [φ]
      rw [sub_smul,one_smul]
    have hm : |1 - ‖w‖⁻¹| * ‖w‖ = |‖w‖-1| := by
      calc
        _ = |(1-‖w‖⁻¹)*‖w‖| := by rw [abs_mul,abs_of_pos hN]
        _ = _ := by rw [sub_mul,one_mul,inv_mul_cancel₀ (ne_of_gt hN)]
    rw [he,norm_smul,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      hm,abs_sub_comm,←hv]
    exact abs_norm_sub_norm_le _ _
  refine ⟨e,φ,heBin,hep,(eigenspace (ActualOperator.laplacian Γ hG) e.val).smul_mem _ hW,hφ,heRank,?_⟩
  calc
    ‖(v : W)-φ‖ ≤ ‖(v : W)-w‖ + ‖w-φ‖ := by
      rw [show (v : W)-φ = ((v : W)-w)+(w-φ) by abel]
      exact norm_add_le _ _
    _ ≤ 4*(ζ/b) := by linarith only [hNormalize,hClose]

end WP.V5.Stage1.LiteralCutTransplant
