import Papers.WP.Proof.Analysis.Painleve.Borel.VolterraOperatorLipschitz
import Papers.WP.Proof.Analysis.Painleve.Borel.VolterraContractionParameters

noncomputable section
namespace WP.Analysis.PainleveBorel
open Set Filter Metric
open scoped Topology NNReal
variable {K : Set ℂ} [CompactSpace K]

lemma weightedVolterra_mapsTo_ball (hK : Convex ℝ K) (h0 : (0:ℂ)∈K)
    (hden : ∀ p : K, (p:ℂ)^2-1≠0)
    (M R b ρ : ℝ) (hM : 0≤M) (hR : 0≤R) (hb : 0<b) (hρ : 0<ρ)
    (hMb : ∀ p : K, ‖((p:ℂ)^2-1)⁻¹‖≤M)
    (hRb : ∀ p : K, ‖(p:ℂ)‖≤R)
    (hs : M*R*ρ≤1/4) (hl : M*R/b≤1/4)
    (hf : M*(6*(196/1875)/b^3)≤ρ/2) :
    MapsTo (weightedVolterraOperator hK h0 hden b)
      (closedBall (0:C(K,ℂ)) ρ) (closedBall 0 ρ) := by
  intro u hu
  have hU : ‖u‖≤ρ := by simpa using hu
  have hlin : (M*R/b)*‖u‖≤ρ/4 := by
    calc
      _ ≤ (1/4)*ρ := mul_le_mul hl hU (norm_nonneg _) (by norm_num)
      _ = _ := by ring
  have hquad : M*(R/2)*‖u‖^2≤ρ/8 := by
    calc
      _ ≤ M*(R/2)*ρ^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hU 2) (by positivity)
      _ = (M*R*ρ)*ρ/2 := by ring
      _ ≤ (1/4)*ρ/2 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hs hρ.le) (by norm_num)
      _ = _ := by ring
  have hn := weightedVolterraOperator_norm_le hK h0 hden M R b hM hR hb hMb hRb u
  have he : M*(6*(196/1875)/b^3+(R/b)*‖u‖+(R/2)*‖u‖^2)=
      M*(6*(196/1875)/b^3)+(M*R/b)*‖u‖+M*(R/2)*‖u‖^2 := by ring
  rw [he] at hn
  change dist _ 0≤ρ
  rw [dist_zero_right]
  linarith

lemma weightedVolterra_half_lipschitz (hK : Convex ℝ K) (h0 : (0:ℂ)∈K)
    (hden : ∀ p : K, (p:ℂ)^2-1≠0)
    (M R b ρ : ℝ) (hM : 0≤M) (hR : 0≤R) (hb : 0<b)
    (hMb : ∀ p : K, ‖((p:ℂ)^2-1)⁻¹‖≤M)
    (hRb : ∀ p : K, ‖(p:ℂ)‖≤R)
    (hs : M*R*ρ≤1/4) (hl : M*R/b≤1/4)
    (u v : C(K,ℂ)) (hu : ‖u‖≤ρ) (hv : ‖v‖≤ρ) :
    ‖weightedVolterraOperator hK h0 hden b u-weightedVolterraOperator hK h0 hden b v‖≤
      (1/2)*‖u-v‖ := by
  have hc : M*(R/b+(R/2)*(‖u‖+‖v‖))≤1/2 := by
    calc
      _ = M*R/b+(M*R/2)*(‖u‖+‖v‖) := by ring
      _ ≤ 1/4+(M*R/2)*(ρ+ρ) := add_le_add hl
        (mul_le_mul_of_nonneg_left (add_le_add hu hv) (by positivity))
      _ = 1/4+M*R*ρ := by ring
      _ ≤ 1/2 := by linarith
  exact (weightedVolterraOperator_sub_norm_le hK h0 hden M R b hM hR hb hMb hRb u v).trans
    (mul_le_mul_of_nonneg_right hc (norm_nonneg _))

/-- A genuine fixed point of the actual native Borel operator on every compact
convex complex set containing 0 and avoiding ±1, with norm-convergent Picard iterates.
Analyticity and identification with the disk germ are separate subsequent lemmas. -/
theorem exists_weightedVolterra_fixedPoint (hK : Convex ℝ K) (h0 : (0:ℂ)∈K)
    (hden : ∀ p : K, (p:ℂ)^2-1≠0) :
    ∃ b : ℝ, 0<b ∧ ∃ u : C(K,ℂ),
      weightedVolterraOperator hK h0 hden b u=u ∧
      Tendsto (fun n : ℕ => (weightedVolterraOperator hK h0 hden b)^[n] 0) atTop (𝓝 u) := by
  let invden : C(K,ℂ) := ⟨fun p => ((p:ℂ)^2-1)⁻¹,
    ((continuous_subtype_val.pow 2).sub continuous_const).inv₀ hden⟩
  let coord : C(K,ℂ) := ⟨fun p => (p:ℂ), continuous_subtype_val⟩
  let M : ℝ := max ‖invden‖ 1
  let R : ℝ := max ‖coord‖ 1
  have hM : 0<M := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hR : 0<R := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hMb (p : K) : ‖((p:ℂ)^2-1)⁻¹‖≤M :=
    (invden.norm_coe_le_norm p).trans (le_max_left _ _)
  have hRb (p : K) : ‖(p:ℂ)‖≤R := (coord.norm_coe_le_norm p).trans (le_max_left _ _)
  obtain ⟨ρ,hρ,b,hb,hs,hl,hf⟩ := exists_volterra_parameters M R hM hR
  let T := weightedVolterraOperator hK h0 hden b
  let S := closedBall (0:C(K,ℂ)) ρ
  have hm : MapsTo T S S := weightedVolterra_mapsTo_ball hK h0 hden M R b ρ hM.le hR.le hb hρ hMb hRb hs hl hf
  let TS : S→S := hm.restrict T S S
  let : CompleteSpace S := (isClosed_closedBall.isComplete : IsComplete S).completeSpace_coe
  let zeroS : S := ⟨0, by change dist (0:C(K,ℂ)) 0≤ρ; simpa using hρ.le⟩
  have hc : ContractingWith (1/2:ℝ≥0) TS := by
    refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr ?_⟩
    intro u v
    change dist (T u) (T v)≤(1/2:ℝ≥0)*dist (u:C(K,ℂ)) (v:C(K,ℂ))
    simp only [dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    exact weightedVolterra_half_lipschitz hK h0 hden M R b ρ hM.le hR.le hb hMb hRb hs hl u v
      (by have hh : dist (u:C(K,ℂ)) 0≤ρ := u.property; simpa only [dist_zero_right] using hh)
      (by have hh : dist (v:C(K,ℂ)) 0≤ρ := v.property; simpa only [dist_zero_right] using hh)
  obtain ⟨u,hu,hlim,_⟩ := hc.exists_fixedPoint zeroS (edist_ne_top _ _)
  refine ⟨b,hb,u,?_,?_⟩
  · exact congrArg (fun u : S => (u:C(K,ℂ))) hu
  · have hsem : Function.Semiconj (fun u : S => (u:C(K,ℂ))) TS T := fun _ => rfl
    have he (n : ℕ) : ((TS^[n] zeroS:S):C(K,ℂ))=T^[n] 0 := hsem.iterate_right n zeroS
    have hh := (continuous_subtype_val.tendsto u).comp hlim
    simpa only [Function.comp_def, he] using hh

end WP.Analysis.PainleveBorel
