import Papers.WP.Proof.Analysis.Painleve.Borel.RefinedVolterraLipschitz

noncomputable section
namespace WP.Analysis.PainleveBorel
open Set Filter Metric
open scoped Topology NNReal
variable {K : Set ℂ} [CompactSpace K]

def rayVolterraWeight (B : ℝ) : ℝ := 4*B+1

def rayVolterraRadius (B : ℝ) : ℝ := 1/(4*B)

lemma rayVolterra_parameters (B : ℝ) (hB : 0<B) :
    0<rayVolterraWeight B ∧ 0<rayVolterraRadius B ∧
    B*rayVolterraRadius B≤1/4 ∧ B/rayVolterraWeight B≤1/4 ∧
    2*(196/1875)*B/(rayVolterraWeight B)^2≤rayVolterraRadius B/2 := by
  have hb : 0<rayVolterraWeight B := by dsimp [rayVolterraWeight]; positivity
  refine ⟨hb,by dsimp [rayVolterraRadius]; positivity,?_,?_,?_⟩
  · dsimp [rayVolterraRadius]
    have he : B*(1/(4*B))=(1/4:ℝ) := by field_simp
    exact he.le
  · apply (div_le_iff₀ hb).mpr
    dsimp [rayVolterraWeight]
    linarith
  · dsimp [rayVolterraRadius]
    rw [div_div]
    apply (div_le_div_iff₀ (pow_pos hb 2) (by positivity : 0<4*B*2)).mpr
    dsimp [rayVolterraWeight]
    nlinarith [sq_nonneg B]

lemma refinedVolterra_mapsTo_ball (hK : Convex ℝ K) (h0 : (0:ℂ)∈K)
    (hden : ∀ p : K, (p:ℂ)^2-1≠0)
    (B b ρ : ℝ) (hB : 0≤B) (hb : 0<b) (hρ : 0<ρ)
    (hBb : ∀ p : K, ‖(p:ℂ)‖*‖((p:ℂ)^2-1)⁻¹‖≤B)
    (hs : B*ρ≤1/4) (hl : B/b≤1/4)
    (hf : 2*(196/1875)*B/b^2≤ρ/2) :
    MapsTo (weightedVolterraOperator hK h0 hden b)
      (closedBall (0:C(K,ℂ)) ρ) (closedBall 0 ρ) := by
  intro u hu
  have hU : ‖u‖≤ρ := by simpa using hu
  have hlin : (B/b)*‖u‖≤ρ/4 := by
    calc
      _ ≤ (1/4)*ρ := mul_le_mul hl hU (norm_nonneg _) (by norm_num)
      _ = _ := by ring
  have hquad : (B/2)*‖u‖^2≤ρ/8 := by
    calc
      _ ≤ (B/2)*ρ^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hU 2) (by positivity)
      _ = (B*ρ)*ρ/2 := by ring
      _ ≤ (1/4)*ρ/2 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hs hρ.le) (by norm_num)
      _ = _ := by ring
  have hn := weightedVolterraOperator_refined_norm_le hK h0 hden B b hB hb hBb u
  change dist _ 0≤ρ
  rw [dist_zero_right]
  linarith

lemma refinedVolterra_half_lipschitz (hK : Convex ℝ K) (h0 : (0:ℂ)∈K)
    (hden : ∀ p : K, (p:ℂ)^2-1≠0)
    (B b ρ : ℝ) (hB : 0≤B) (hb : 0<b)
    (hBb : ∀ p : K, ‖(p:ℂ)‖*‖((p:ℂ)^2-1)⁻¹‖≤B)
    (hs : B*ρ≤1/4) (hl : B/b≤1/4)
    (u v : C(K,ℂ)) (hu : ‖u‖≤ρ) (hv : ‖v‖≤ρ) :
    ‖weightedVolterraOperator hK h0 hden b u-weightedVolterraOperator hK h0 hden b v‖≤
      (1/2)*‖u-v‖ := by
  have hc : B*(1/b+(‖u‖+‖v‖)/2)≤1/2 := by
    calc
      _ = B/b+(B/2)*(‖u‖+‖v‖) := by ring
      _ ≤ 1/4+(B/2)*(ρ+ρ) := add_le_add hl
        (mul_le_mul_of_nonneg_left (add_le_add hu hv) (by positivity))
      _ = 1/4+B*ρ := by ring
      _ ≤ 1/2 := by linarith
  exact (weightedVolterraOperator_refined_sub_norm_le hK h0 hden B b hB hb hBb u v).trans
    (mul_le_mul_of_nonneg_right hc (norm_nonneg _))

/-- Uniformly bounded actual fixed point at parameters depending only on B. -/
theorem exists_refinedVolterra_fixedPoint (hK : Convex ℝ K) (h0 : (0:ℂ)∈K)
    (hden : ∀ p : K, (p:ℂ)^2-1≠0) (B : ℝ) (hB : 0<B)
    (hBb : ∀ p : K, ‖(p:ℂ)‖*‖((p:ℂ)^2-1)⁻¹‖≤B) :
    ∃ u : C(K,ℂ), ‖u‖≤rayVolterraRadius B ∧
      weightedVolterraOperator hK h0 hden (rayVolterraWeight B) u=u ∧
      Tendsto (fun n : ℕ => (weightedVolterraOperator hK h0 hden (rayVolterraWeight B))^[n] 0)
        atTop (𝓝 u) := by
  rcases rayVolterra_parameters B hB with ⟨hb,hρ,hs,hl,hf⟩
  let b := rayVolterraWeight B
  let ρ := rayVolterraRadius B
  let T := weightedVolterraOperator hK h0 hden b
  let S := closedBall (0:C(K,ℂ)) ρ
  have hm : MapsTo T S S := refinedVolterra_mapsTo_ball hK h0 hden B b ρ hB.le hb hρ hBb hs hl hf
  let TS : S→S := hm.restrict T S S
  let : CompleteSpace S := (isClosed_closedBall.isComplete : IsComplete S).completeSpace_coe
  let zeroS : S := ⟨0, by change dist (0:C(K,ℂ)) 0≤ρ; simpa using hρ.le⟩
  have hc : ContractingWith (1/2:ℝ≥0) TS := by
    refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr ?_⟩
    intro u v
    change dist (T u) (T v)≤(1/2:ℝ≥0)*dist (u:C(K,ℂ)) (v:C(K,ℂ))
    simp only [dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    exact refinedVolterra_half_lipschitz hK h0 hden B b ρ hB.le hb hBb hs hl u v
      (by have hh : dist (u:C(K,ℂ)) 0≤ρ := u.property; simpa only [dist_zero_right] using hh)
      (by have hh : dist (v:C(K,ℂ)) 0≤ρ := v.property; simpa only [dist_zero_right] using hh)
  obtain ⟨u,hu,hlim,_⟩ := hc.exists_fixedPoint zeroS (edist_ne_top _ _)
  refine ⟨u,?_,?_,?_⟩
  · have hh : dist (u:C(K,ℂ)) 0≤ρ := u.property
    simpa only [dist_zero_right] using hh
  · exact congrArg (fun u : S => (u:C(K,ℂ))) hu
  · have hsem : Function.Semiconj (fun u : S => (u:C(K,ℂ))) TS T := fun _ => rfl
    have he (n : ℕ) : ((TS^[n] zeroS:S):C(K,ℂ))=T^[n] 0 := hsem.iterate_right n zeroS
    have hh := (continuous_subtype_val.tendsto u).comp hlim
    simpa only [Function.comp_def, he] using hh

end WP.Analysis.PainleveBorel
