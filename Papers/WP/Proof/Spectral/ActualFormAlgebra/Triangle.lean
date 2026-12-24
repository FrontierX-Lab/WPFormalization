import Papers.WP.Proof.Spectral.ActualDualEnergy

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.ActualFormAlgebra
open WP.V5.Task2.CriticalMoving ActualOperator
open WP.V5.DenseSpectral.ActualDualEnergy
open Filter
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology
variable (Γ:Subgroup SL(2,ℝ))[DiscreteTopology Γ][IsCancelSMul Γ ℍ]
variable (hG:PartialSpectral.GraphSingleValued (closedDifferentialGraph Γ))

/-- Exact pointwise half-domain substitution for the original dual
supremum. No positivity, self-adjointness, or form axiom is needed. -/
lemma half_domain_expression (u:H Γ)(v:(laplacian Γ hG).domain):
 let w:=(1/2:ℂ) • v
 2*(inner ℂ u (laplacian Γ hG w)).re-
   (inner ℂ (w:H Γ) (laplacian Γ hG w)).re=
 (inner ℂ u (laplacian Γ hG v)).re-
   (inner ℂ (v:H Γ) (laplacian Γ hG v)).re/4:=by
 dsimp only
 rw [LinearPMap.map_smul,Submodule.coe_smul,
   inner_smul_right,inner_smul_left,inner_smul_right]
 norm_num [Complex.mul_re]
 ring

/-- The ACTUAL extended dual energy obeys the quadratic sum bound.
The factor2 is proved by half-domain substitution, not assumed. -/
theorem actual_energy_add_le (u v:H Γ):
 energy Γ hG (u+v) ≤ 2*energy Γ hG u+2*energy Γ hG v:=by
 apply iSup_le
 intro a
 let b:(laplacian Γ hG).domain:=(1/2:ℂ) • a
 have hu:ENNReal.ofReal (2*(inner ℂ u (laplacian Γ hG b)).re-
   (inner ℂ (b:H Γ) (laplacian Γ hG b)).re) ≤ energy Γ hG u:=by
   unfold energy
   exact le_iSup_of_le b le_rfl
 have hv:ENNReal.ofReal (2*(inner ℂ v (laplacian Γ hG b)).re-
   (inner ℂ (b:H Γ) (laplacian Γ hG b)).re) ≤ energy Γ hG v:=by
   unfold energy
   exact le_iSup_of_le b le_rfl
 rw [half_domain_expression Γ hG u a] at hu
 rw [half_domain_expression Γ hG v a] at hv
 have he:2*(inner ℂ (u+v) (laplacian Γ hG a)).re-
   (inner ℂ (a:H Γ) (laplacian Γ hG a)).re=
   2*((inner ℂ u (laplacian Γ hG a)).re-(inner ℂ (a:H Γ) (laplacian Γ hG a)).re/4+
     ((inner ℂ v (laplacian Γ hG a)).re-(inner ℂ (a:H Γ) (laplacian Γ hG a)).re/4)):=by
   rw [inner_add_left,Complex.add_re]
   ring
 change ENNReal.ofReal _ ≤ _
 rw [he,ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
 let x:ℝ:=(inner ℂ u (laplacian Γ hG a)).re-(inner ℂ (a:H Γ) (laplacian Γ hG a)).re/4
 let y:ℝ:=(inner ℂ v (laplacian Γ hG a)).re-(inner ℂ (a:H Γ) (laplacian Γ hG a)).re/4
 change ENNReal.ofReal 2*ENNReal.ofReal (x+y) ≤ _
 calc
  _ ≤ ENNReal.ofReal 2*(ENNReal.ofReal x+ENNReal.ofReal y):=by
    gcongr
    exact ENNReal.ofReal_add_le
  _ ≤ ENNReal.ofReal 2*(energy Γ hG u+energy Γ hG v):=by
    gcongr
  _ = _:=by norm_num only [ENNReal.ofReal_ofNat];rw [mul_add]

private lemma actual_energy_neg_le (u:H Γ):energy Γ hG (-u) ≤ energy Γ hG u:=by
 apply iSup_le
 intro v
 apply le_iSup_of_le (-v)
 apply le_of_eq
 congr 1
 rw [LinearPMap.map_neg,Submodule.coe_neg]
 simp only [inner_neg_left,inner_neg_right,Complex.neg_re,neg_neg]

/-- Negation preserves the SAME original dual-sup energy, including
infinite-energy vectors. -/
theorem actual_energy_neg (u:H Γ):energy Γ hG (-u)=energy Γ hG u:=by
 apply le_antisymm (actual_energy_neg_le Γ hG u)
 simpa only [neg_neg] using actual_energy_neg_le Γ hG (-u)

/-- Exact quantitative form-Cauchy input from the two actual errors
relative to ONE original limit vector. No abstract quadratic axiom. -/
theorem actual_energy_difference_le (f u v:H Γ):
 energy Γ hG (u-v) ≤ 2*energy Γ hG (f-u)+2*energy Γ hG (f-v):=by
 have h:=actual_energy_add_le Γ hG (-(f-u)) (f-v)
 rw [actual_energy_neg] at h
 simpa only [neg_sub,sub_add_sub_cancel] using h

/-- A genuine form approximation is uniformly form-Cauchy in BOTH
indices. This is the exact input for constructing actual chart L2
derivative limits; it does not assume a quadratic-form field. -/
theorem actual_energy_difference_tendsto_zero
 (F:ℕ→H Γ)(f:H Γ)
 (h:Tendsto (fun i=>energy Γ hG (f-F i)) atTop (nhds 0)):
 Tendsto (fun ij:ℕ×ℕ=>energy Γ hG (F ij.1-F ij.2))
   (atTop ×ˢ atTop) (nhds 0):=by
 have h1:Tendsto (fun ij:ℕ×ℕ=>energy Γ hG (f-F ij.1))
   (atTop ×ˢ atTop) (nhds 0):=h.comp tendsto_fst
 have h2:Tendsto (fun ij:ℕ×ℕ=>energy Γ hG (f-F ij.2))
   (atTop ×ˢ atTop) (nhds 0):=h.comp tendsto_snd
 have hu:=ENNReal.Tendsto.const_mul (a:=2) h1
   (Or.inr (by norm_num : (2:ℝ≥0∞)≠⊤))
 have hv:=ENNReal.Tendsto.const_mul (a:=2) h2
   (Or.inr (by norm_num : (2:ℝ≥0∞)≠⊤))
 have ht:Tendsto (fun ij:ℕ×ℕ=>
   2*energy Γ hG (f-F ij.1)+2*energy Γ hG (f-F ij.2))
   (atTop ×ˢ atTop) (nhds 0):=by simpa only [mul_zero,add_zero] using hu.add hv
 apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
 · exact Eventually.of_forall fun _=>bot_le
 · exact Eventually.of_forall fun ij=>actual_energy_difference_le Γ hG f (F ij.1) (F ij.2)

end WP.V5.Spectral.ActualFormAlgebra
