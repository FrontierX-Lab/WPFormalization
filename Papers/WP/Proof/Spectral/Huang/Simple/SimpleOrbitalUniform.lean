import Papers.WP.Proof.Spectral.Huang.Simple.SimpleOrbitalError
import Papers.WP.Proof.Spectral.Huang.Nonsimple.CarrierTypeBudget

noncomputable section
universe u v
namespace WP.V5.Spectral.RetainedProof
open WP WP.External RawFollowup Finset Real

lemma simple_support_length_budget (C R:ℕ)(T:ℝ)(hC:8 ≤ C)(hT:0 ≤ T) :
    (1+T)^(2*R+4) ≤ ((C*huangOrder R T:ℕ):ℝ)^(C*huangOrder R T) := by
  let ρ:=huangOrder R T
  have hρ:1 ≤ ρ:=huang_order_pos R T
  have hR:R+1 ≤ ρ:=huang_order_ge R T
  have hceil:⌈T⌉₊ ≤ ρ:=by dsimp [ρ];unfold huangOrder;omega
  have hTρ:T ≤ ρ:=(Nat.le_ceil T).trans (Nat.cast_le.mpr hceil)
  have hbase:1+T ≤ ((C*ρ:ℕ):ℝ):=by
    have hCN:(8:ℝ) ≤ C:=by exact_mod_cast hC
    have hρR:(1:ℝ) ≤ ρ:=by exact_mod_cast hρ
    push_cast
    nlinarith
  have hbig:(1:ℝ) ≤ ((C*ρ:ℕ):ℝ):=by exact_mod_cast (show 1 ≤ C*ρ by nlinarith)
  exact (pow_le_pow_left₀ (by linarith) hbase _).trans (pow_le_pow_right₀ hbig (by nlinarith))

/-- Actual simple orbital expansion on the common support/order threshold;
its coefficients remain literal genus-independent repetition integrals. -/
theorem actual_simple_orbital_uniform (P:PsiTheory)(G:WeilPeterssonGeometry.{u,v} P) :
    ∃C:ℕ,8 ≤ C ∧ ∀(g n R:ℕ)(f:ℝ→ℝ)(T B E:ℝ),
      3 ≤ g → HuangTest f T B → 0 ≤ E →
      ((C*huangOrder R T:ℕ):ℝ)^C*(n+1:ℝ) ≤ g → 2*R<ambientFactorialIndex g n →
      (∀y:ℝ,0 ≤ y → orderedSeparatingTail G g n (R+1) y ≤ E*exp y) →
      |huangSimpleIntegral G g n f-huangLeadingOrbital f-
        ∑j∈Icc 1 R,actualSimpleCoefficient G n R j f/(g:ℝ)^j| ≤
        (E+(n+1:ℝ)^(R+2)/(g:ℝ)^(R+1)*((C*huangOrder R T:ℕ):ℝ)^(C*huangOrder R T))*
          ((C*huangOrder R T:ℕ):ℝ)^(C*huangOrder R T)*exp (3*T)*B := by
  obtain ⟨C,hC,hmain⟩:=actual_simple_orbital_error P G
  refine ⟨C,hC,?_⟩
  intro g n R f T B E hg hf hE hdom hN htail
  have hT:=hf.1
  let ρ:=huangOrder R T
  have hρ:1 ≤ ρ:=huang_order_pos R T
  have hR:R+1 ≤ ρ:=huang_order_ge R T
  have hbaseNat:C*(R+1) ≤ C*ρ:=Nat.mul_le_mul_left C hR
  have hbase:((C*(R+1):ℕ):ℝ) ≤ ((C*ρ:ℕ):ℝ):=by exact_mod_cast hbaseNat
  have hdom':((C*(R+1):ℕ):ℝ)^C*(n+1:ℝ) ≤ g:=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hbase _) (by positivity)).trans hdom
  have hh:=hmain g n R f T B E hg hf hE hdom' hN htail
  have hinner:((C*(R+1):ℕ):ℝ)^(C*(R+1)) ≤ ((C*ρ:ℕ):ℝ)^(C*ρ):=by
    have h:=full_cost_power_mono (C*(R+1)) (C*ρ) 1 (by nlinarith) (by omega) hbaseNat
    simpa only [Nat.mul_one] using h
  have hM:E+(n+1:ℝ)^(R+2)/(g:ℝ)^(R+1)*((C*(R+1):ℕ):ℝ)^(C*(R+1)) ≤
      E+(n+1:ℝ)^(R+2)/(g:ℝ)^(R+1)*((C*ρ:ℕ):ℝ)^(C*ρ):=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left hinner (by positivity))
  have hM0:0 ≤ E+(n+1:ℝ)^(R+2)/(g:ℝ)^(R+1)*((C*ρ:ℕ):ℝ)^(C*ρ):=by positivity
  apply hh.trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul hM (simple_support_length_budget C R T hC hf.1) (by positivity) hM0)
    (exp_le_exp.mpr (by linarith [hf.1])) (exp_pos _).le (by positivity)) hf.2.1

end WP.V5.Spectral.RetainedProof
