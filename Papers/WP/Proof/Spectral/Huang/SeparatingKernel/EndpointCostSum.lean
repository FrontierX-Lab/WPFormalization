import Papers.WP.Proof.Spectral.Huang.SeparatingKernel.EndpointError
import Papers.WP.Proof.Spectral.Huang.Scalar.RetainedCostBudget

noncomputable section
namespace WP.V5.Spectral.RetainedProof
open Finset

lemma retained_endpoint_card_bound (R n:ℕ) :
    Fintype.card (AvailableRetainedEndpoint R n) ≤ 2*(R+3)^2 := by
  have hs:Fintype.card (SmallSeparatingEndpoint R) ≤ (R+3)^2:=by
    apply (Fintype.card_subtype_le _).trans
    simp only [Fintype.card_prod,Fintype.card_fin]
    nlinarith
  calc
    _ ≤ Fintype.card (OrderedRetainedEndpoint R):=Fintype.card_subtype_le _
    _ = 2*Fintype.card (SmallSeparatingEndpoint R):=by simp only [OrderedRetainedEndpoint,Fintype.card_prod,Fintype.card_fin]
    _ ≤ _:=Nat.mul_le_mul_left 2 hs

/-- The two ordered placements are counted exactly once each. The finite cost
bound is uniform in the availability n, with no desired kernel premise. -/
theorem actual_endpoint_cost_sum (B:ℝ)(c:ℕ)(hB:1 ≤ B)(hc:2 ≤ c) :
    ∃D:ℕ,8 ≤ D ∧ ∀R n:ℕ,
      (∑e:AvailableRetainedEndpoint R n,endpointCost B c e) ≤
        2*((D*(R+1):ℕ):ℝ)^(D*(R+1)) := by
  obtain ⟨D,hD,_hDc,hbudget⟩:=retained_record_cost_budget B c hB hc
  refine ⟨D,hD,?_⟩
  intro R n
  let K:ℝ:=((R+3:ℕ):ℝ)^2
  let Q:ℝ:=((D*(R+1):ℕ):ℝ)^(D*(R+1))
  have hK:0<K:=by dsimp [K];positivity
  have hQ:0 ≤ Q:=by dsimp [Q];positivity
  have hcard:(Fintype.card (AvailableRetainedEndpoint R n):ℝ) ≤ 2*K:=by
    dsimp [K]
    exact_mod_cast retained_endpoint_card_bound R n
  have hcost (e:AvailableRetainedEndpoint R n) : endpointCost B c e*K ≤ Q:=by
    obtain ⟨hδ,hd,hp,hdim,hh,ha⟩:=endpoint_local_conditions e
    have h:=hbudget (R+1) R (endpointDeficit e) e.val.2.val.1 1 (by omega) le_rfl hd hh (by omega)
    simpa [endpointCost,K,Q] using h
  have hsum:(∑e:AvailableRetainedEndpoint R n,endpointCost B c e)*K ≤ (2*Q)*K:=by
    calc
      _ = ∑e:AvailableRetainedEndpoint R n,endpointCost B c e*K:=by rw [sum_mul]
      _ ≤ ∑_e:AvailableRetainedEndpoint R n,Q:=sum_le_sum (fun e _=>hcost e)
      _ = (Fintype.card (AvailableRetainedEndpoint R n):ℝ)*Q:=by simp
      _ ≤ (2*K)*Q:=mul_le_mul_of_nonneg_right hcard hQ
      _ = _:=by ring
  exact (mul_le_mul_iff_left₀ hK).mp hsum

lemma two_cost_power_mono (D C ρ:ℕ)(hD:1 ≤ D)(hDC:D+1 ≤ C)(hρ:1 ≤ ρ) :
    (2:ℝ)*((D*ρ:ℕ):ℝ)^(D*ρ) ≤ ((C*ρ:ℕ):ℝ)^(C*ρ) := by
  have hbase:((D*ρ:ℕ):ℝ) ≤ ((C*ρ:ℕ):ℝ):=by exact_mod_cast (show D*ρ ≤ C*ρ by nlinarith)
  have htwo:(2:ℝ) ≤ ((C*ρ:ℕ):ℝ):=by exact_mod_cast (show 2 ≤ C*ρ by nlinarith)
  have hbig:(1:ℝ) ≤ ((C*ρ:ℕ):ℝ):=by linarith
  calc
    _ ≤ ((C*ρ:ℕ):ℝ)*((C*ρ:ℕ):ℝ)^(D*ρ):=mul_le_mul htwo
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hbase _) (by positivity) (by positivity)
    _ = ((C*ρ:ℕ):ℝ)^(D*ρ+1):=by rw [pow_succ];ring
    _ ≤ _:=pow_le_pow_right₀ hbig (by nlinarith)

end WP.V5.Spectral.RetainedProof
