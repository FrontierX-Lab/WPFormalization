import Papers.WP.Proof.Coefficients.V5CompactParentSignedShifts.LocalMass

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Topology
namespace WP.V5.Stage1.CompactParent
open Set Filter WP.RandomGeometry

/-- Generic ACTUAL Phi-coefficient ratio corollary of the same-parent-x
LLT on a compact interior. Its model-center identity is discharged internally
by the actual primitive-saddle theorem below; it is not a source result field. -/
theorem model_compact_signed_shift (P : PsiTheory) (gs : ℕ → ℕ) (xs : ℕ → ℝ) (ms : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop) (hm : Tendsto ms atTop atTop)
    (a b : ℝ) (ha : 0<a) (hb : b<xCritical) (hx : ∀ j, xs j∈Icc a b)
    (hcenter : ∀ j, (ms j : ℝ)=(complexity (gs j) 1 : ℝ)*Psi (xs j)) (s : ℤ) :
    Tendsto (fun j => realCoeff (iteratedDeriv 1 (Phi P (gs j))) (((ms j : ℤ)-s).toNat)/
      (xs j^s*realCoeff (iteratedDeriv 1 (Phi P (gs j))) (ms j))) atTop (𝓝 (1 : ℝ)) := by
  have hxi : ∀ j, xs j∈Ioo (0 : ℝ) xCritical := fun j => ⟨ha.trans_le (hx j).1,(hx j).2.trans_lt hb⟩
  have hσ := compact_sigma_tendsto_atTop gs xs hg a b ha hb hx
  have hbase := center_scaled_mass_tendsto P gs xs ms hg hxi hm hcenter
  have hnum := signed_scaled_mass_tendsto P gs xs ms hg hxi hm hcenter hσ s
  have hc : (1 : ℝ)/Real.sqrt (2*Real.pi)≠0 := by positivity
  have hratio := hnum.div hbase hc
  rw [div_self hc] at hratio
  apply hratio.congr'
  filter_upwards [signed_index_eventually ms hm s,hg.eventually_ge_atTop 1,hσ.eventually_ge_atTop 1] with j hj hgj hσj
  let k := ((ms j : ℤ)-s).toNat
  have hindex : (k : ℤ)+s=(ms j : ℤ) := by
    have hi := Int.toNat_of_nonneg hj.1
    dsimp only [k]
    omega
  have hpow : xs j^(ms j)=xs j^k*xs j^s := by
    calc
      _ = xs j^(ms j : ℤ) := (zpow_natCast _ _).symm
      _ = xs j^((k : ℤ)+s) := by rw [hindex]
      _ = xs j^(k : ℤ)*xs j^s := zpow_add₀ (hxi j).1.ne' _ _
      _ = _ := by rw [zpow_natCast]
  have hs : Stable (gs j) 1 := by unfold Stable;omega
  have hF := markedF_positive_cusp_weight P (gs j) 1 (by omega) hs (xs j) ⟨(hxi j).1.le,(hxi j).2⟩
  have hf : 0<realCoeff (iteratedDeriv 1 (Phi P (gs j))) (ms j) := by
    rw [marked_one_realCoeff_volume]
    exact div_pos (diagonal_volume_pos_nonempty P (gs j) (ms j+1) (by omega) (by unfold Stable;omega)) (by positivity)
  have hσne : Real.sqrt ((complexity (gs j) 1 : ℝ)*euler Psi (xs j))≠0 := by linarith
  have hxp : xs j^s≠0 := zpow_ne_zero s (hxi j).1.ne'
  symm
  change realCoeff (iteratedDeriv 1 (Phi P (gs j))) k/
    (xs j^s*realCoeff (iteratedDeriv 1 (Phi P (gs j))) (ms j))=
    (Real.sqrt ((complexity (gs j) 1 : ℝ)*euler Psi (xs j))*cuspMass P (gs j) 1 k (xs j))/
      (Real.sqrt ((complexity (gs j) 1 : ℝ)*euler Psi (xs j))*cuspMass P (gs j) 1 (ms j) (xs j))
  unfold cuspMass
  rw [hpow]
  field_simp [hF.ne',hf.ne',hσne,(hxi j).1.ne',hxp]

/-- Actual original parent saddle, every fixed SIGNED coefficient shift,
compact positive density range. The model center is PROVED from its literal
saddle definition; no density endpoint, variance or mean estimate is assumed. -/
theorem actual_parent_compact_signed_shift (P : PsiTheory) (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop) (hn : Tendsto ns atTop atTop)
    (hgp : ∀ j, 1 ≤ gs j) (hnp : ∀ j, 2 ≤ ns j)
    (a b : ℝ) (ha : 0<a) (hb : b<xCritical)
    (hx : ∀ j, primitiveSaddleX (gs j) (ns j)∈Icc a b) (s : ℤ) :
    Tendsto (fun j => realCoeff (iteratedDeriv 1 (Phi P (gs j))) (((((ns j-1 : ℕ) : ℤ)-s).toNat))/
      (primitiveSaddleX (gs j) (ns j)^s*realCoeff (iteratedDeriv 1 (Phi P (gs j))) (ns j-1)))
      atTop (𝓝 (1 : ℝ)) := by
  have hm : Tendsto (fun j => ns j-1) atTop atTop := by
    apply tendsto_atTop.2
    intro c
    filter_upwards [hn.eventually_ge_atTop (c+1)] with j hj
    omega
  have hcenter (j : ℕ) : ((ns j-1 : ℕ) : ℝ)=(complexity (gs j) 1 : ℝ)*Psi (primitiveSaddleX (gs j) (ns j)) := by
    have hgR : (1 : ℝ)≤gs j := by exact_mod_cast hgp j
    have hh : 0<2*(gs j : ℝ)-1 := by linarith
    have hmpos : (0 : ℝ)<((ns j-1 : ℕ) : ℝ) := by exact_mod_cast (show 0<ns j-1 by have:=hnp j;omega)
    have hs := Analysis.physicalDensitySaddle_spec
      (((ns j-1 : ℕ) : ℝ)/(2*(gs j : ℝ)-1)) (div_pos hmpos hh)
    have he : XR (densityY (2*(((ns j-1 : ℕ) : ℝ)/(2*(gs j : ℝ)-1))))=primitiveSaddleX (gs j) (ns j) := by
      unfold primitiveSaddleX
      congr 2
      ring
    rw [he] at hs
    rw [primitive_complexity (gs j) (hgp j),hs.2]
    field_simp
  exact model_compact_signed_shift P gs (fun j => primitiveSaddleX (gs j) (ns j)) (fun j => ns j-1)
    hg hm a b ha hb hx hcenter s

end WP.V5.Stage1.CompactParent
