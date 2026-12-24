import Papers.WP.Proof.Spectral.Dense.CuspPenalty.ActualOrderedSaddle
import Papers.WP.Proof.Spectral.Dense.CuspPenalty.CheapRegion
import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.GenusEndpoint
import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.GenusWindow
import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.CentralProof

/-! The actual ordered WP volume factor in the zero-positive-complement
sector of (R.16). -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

universe u v w z

namespace WP.V5.DenseGeometry
open WP WP.External WP.Critical WP.RandomGeometry WP.TightSeparating
open WP.V5.Stage1.StableGenusGamma WP.V5.Stage1.StableParentProfile
open Filter Set
open scoped _root_.Topology BigOperators Classical

private lemma no_complement_endpoint :
    ∃ K x₀ : ℝ, 1 ≤ K ∧ 0 < x₀ ∧ x₀ < xCritical ∧ ∀ x ∈ Ioo x₀ xCritical,
      ∀ g : ℕ, 1 ≤ g →
        endpointZ x^(2*g-1) * Real.rpow (endpointRho x) (-1/2 : ℝ) ≤
          K^(2*g) * Real.rpow (1-x/xCritical) ((5/2 : ℝ)*(g:ℝ)-3/2) := by
  obtain ⟨B,x₁,hB,hx₁,hx₁c,hUpper⟩ := EndpointPower.power_bounds
  let R := 3 / Real.rpow ((Analysis.criticalB/2)/xCritical) (1/2 : ℝ)
  have hR : 0 < R := by dsimp [R]; positivity [Analysis.criticalB_pos,Analysis.xCritical_pos_parameter]
  have hr : ∀ᶠ x in 𝓝[<] xCritical,
      R/2 < endpointRho x / Real.rpow (1-x/xCritical) (1/2 : ℝ) :=
    EndpointPower.rho_ratio_tendsto.eventually
      (eventually_gt_nhds (half_lt_self hR))
  rw [eventually_nhdsWithin_iff] at hr
  obtain ⟨δ,hδ,hδr⟩ := Metric.eventually_nhds_iff.mp hr
  let x₀ := max x₁ (xCritical-δ/2)
  let K := max B (Real.rpow (R/2) (-1/2 : ℝ))
  have hK : 1 ≤ K := hB.trans (le_max_left _ _)
  have hx0 : 0 < x₀ := hx₁.trans_le (le_max_left _ _)
  have hx0c : x₀ < xCritical := max_lt_iff.mpr ⟨hx₁c,by linarith⟩
  refine ⟨K,x₀,hK,hx0,hx0c,?_⟩
  intro x hx g hg
  let ε := 1-x/xCritical
  have hε : 0 < ε := sub_pos.mpr ((div_lt_one Analysis.xCritical_pos_parameter).mpr hx.2)
  have hRhalf : 0 < R/2 := half_pos hR
  have hE : 0 < Real.rpow ε (1/2 : ℝ) := Real.rpow_pos_of_pos hε _
  have hLow : R/2*Real.rpow ε (1/2 : ℝ) ≤ endpointRho x :=
    (le_div_iff₀ hE).mp (hδr
      (by rw [Real.dist_eq,abs_of_neg (sub_neg.mpr hx.2)]
          have hh : xCritical-δ/2 ≤ x₀ := le_max_right _ _
          linarith [hx.1]) hx.2).le
  have hUpper' := hUpper x ⟨(le_max_left _ _).trans_lt hx.1,hx.2⟩
  have hZ : endpointZ x ≤ K*Real.rpow ε (5/4 : ℝ) :=
    hUpper'.2.2.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg hε.le _))
  have hρ : Real.rpow (endpointRho x) (-1/2 : ℝ) ≤ K*Real.rpow ε (-1/4 : ℝ) := by
    calc
      _ ≤ Real.rpow (R/2*Real.rpow ε (1/2 : ℝ)) (-1/2 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (mul_pos hRhalf hE) hLow (by norm_num)
      _ = Real.rpow (R/2) (-1/2 : ℝ)*Real.rpow ε (-1/4 : ℝ) := by
        simp only [Real.rpow_eq_pow]
        rw [Real.mul_rpow (x := R/2) (y := ε ^ (1/2 : ℝ)) hRhalf.le hE.le,
          ←Real.rpow_mul hε.le]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hε.le _)
  have hgt : 1 ≤ 2*g := by omega
  have he : (5/4 : ℝ)*((2*g-1 : ℕ):ℝ)+(-1/4) = (5/2 : ℝ)*(g:ℝ)-3/2 := by
    rw [Nat.cast_sub hgt]
    push_cast
    ring
  calc
    _ ≤ (K*Real.rpow ε (5/4 : ℝ))^(2*g-1) * (K*Real.rpow ε (-1/4 : ℝ)) := by
      exact mul_le_mul (pow_le_pow_left₀ hUpper'.2.1 hZ _) hρ
        (Real.rpow_nonneg ((mul_pos hRhalf hE).le.trans hLow) _)
        (pow_nonneg (mul_nonneg (zero_le_one.trans hK) (Real.rpow_nonneg hε.le _)) _)
    _ = _ := by
      change _ = K^(2*g) * Real.rpow ε _
      simp only [Real.rpow_eq_pow]
      rw [mul_pow,←Real.rpow_mul_natCast hε.le]
      rw [mul_mul_mul_comm,←pow_succ,show 2*g-1+1=2*g by omega,←Real.rpow_add hε,he]

private lemma no_complement_gamma (g l : ℕ) (hg : 2 ≤ g) :
    Real.Gamma (((2*g-2+l : ℕ):ℝ)+1) /
      ((l.factorial:ℝ) * gammaWeight (complexity g 1)) ≤
      (2 : ℝ)^(4*g+l) := by
  let H := 2*g-2
  have hp : complexity g 1 = H+1 := by unfold complexity H;omega
  have hΓ : Real.Gamma ((H:ℝ)+1) = (H.factorial:ℝ) := Real.Gamma_nat_eq_factorial H
  have hΓl : Real.Gamma (((H+l:ℕ):ℝ)+1) = ((H+l).factorial:ℝ) := Real.Gamma_nat_eq_factorial _
  have hRootPos : 0 < Real.sqrt ((H+1:ℕ):ℝ) := by positivity
  have hF : (0 : ℝ) < H.factorial := by positivity
  have hlF : (0 : ℝ) < l.factorial := by positivity
  have hRatio : (((H+l).factorial : ℝ) /
      ((l.factorial:ℝ)*((H.factorial:ℝ)/Real.sqrt ((H+1:ℕ):ℝ)))) =
      (((H+l).choose l:ℕ):ℝ)*Real.sqrt ((H+1:ℕ):ℝ) := by
    have h := Nat.add_choose_mul_factorial_mul_factorial H l
    have h' : (((H+l).choose l:ℕ):ℝ)*(H.factorial:ℝ)*(l.factorial:ℝ) =
        ((H+l).factorial:ℝ) := by exact_mod_cast h
    rw [←h']
    field_simp
  have hR : Real.sqrt ((H+1:ℕ):ℝ) ≤ (2:ℝ)^(H+1) := by
    have hC : ((H+1:ℕ):ℝ) ≤ (2:ℝ)^(H+1) := by
      exact_mod_cast (H+1).lt_two_pow_self.le
    have h₁ : (1:ℝ) ≤ ((H+1:ℕ):ℝ) := by exact_mod_cast Nat.le_add_left 1 H
    refine le_trans ((Real.sqrt_le_left (by positivity)).mpr ?_) hC
    nlinarith
  change Real.Gamma (((H+l:ℕ):ℝ)+1) / _ ≤ _
  have hΓ' : Real.Gamma ((H+1:ℕ):ℝ) = (H.factorial:ℝ) := by
    simpa only [Nat.cast_add,Nat.cast_one] using hΓ
  rw [hΓl,hp,gammaWeight,hΓ']
  rw [hRatio]
  have hchoose : (((H+l).choose l:ℕ):ℝ) ≤ (2:ℝ)^(H+l) := by exact_mod_cast Nat.choose_le_two_pow _ _
  calc
    _ ≤ (2:ℝ)^(H+l)*(2:ℝ)^(H+1) :=
      mul_le_mul hchoose hR (Real.sqrt_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [←pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by dsimp [H]; omega)

private lemma parent_no_complement_bound (P : PsiTheory) :
    ∃ A : ℝ, 0 < A ∧ ∀ g : ℕ, 2 ≤ g → ∀ x ∈ Ico (0 : ℝ) xCritical,
      1 / markedF P g 1 x ≤
        A * (4:ℝ)^g * (endpointZ x^(2*g-1)*Real.rpow (endpointRho x) (-1/2:ℝ)) /
          gammaWeight (complexity g 1) := by
  obtain ⟨A,C,hA,hC,hp⟩ := actual_parent_gamma_profile P
  refine ⟨A,hA,?_⟩
  intro g hg x hx
  have he := hp g 0 0 (Fin.elim0 : Fin 0 → ℕ) (by omega) (fun i => i.elim0) x hx
  have hp : complexity g 1 = 2*g-1 := by unfold complexity;omega
  simp [stableGenusValue,genusGammaSum,stableGenusAllocations,endpointFactor,totalComplexity,
    endpointZ,endpointRho,zpow_natCast,hp] at he ⊢
  convert he using 1
  ring

/-- The exact (R.8) saddle for the nonpositive-complement sector has the
(R.16) endpoint factor, with uniform constants before all topologies. -/
theorem no_positive_complement_saddle_bound (P : PsiTheory) :
    ∃ C B x₀ : ℝ, 0 < C ∧ 1 ≤ B ∧ 0 < x₀ ∧ x₀ < xCritical ∧
      ∀ g n h l v : ℕ, 2 ≤ g → g=h+v → 1 ≤ l+2*v →
        primitiveSaddleX g n ∈ Ioo x₀ xCritical → ∀ θ ∈ Icc (0:ℝ) 1,
        allocationSaddleValue P g n h l v 0 Fin.elim0 Fin.elim0 θ ≤
          C*(n:ℝ)*parentSigma g n*B^(g+(l+2*v))*
            Real.rpow (denseEpsilon g n) ((5/2 : ℝ)*(g:ℝ)-3/2) := by
  obtain ⟨A,hA,hparent⟩ := parent_no_complement_bound P
  obtain ⟨T,xT,hT,hxT,hxTc,hcentral⟩ := cusp_penalty_central_proved P
  obtain ⟨M,xM,hM,hxM,hxMc,hplanar⟩ := GenusBridge.planar_bounds P
  obtain ⟨E,xE,hE,hxE,hxEc,hendpoint⟩ := no_complement_endpoint
  let x₀ := max xT (max xM xE)
  have hx0 : 0 < x₀ := hxT.trans_le (le_max_left _ _)
  have hx0c : x₀ < xCritical := max_lt_iff.mpr ⟨hxTc,max_lt_iff.mpr ⟨hxMc,hxEc⟩⟩
  let B := max (4:ℝ) (max T (max M E))
  have hB₄ : 4 ≤ B := le_max_left _ _
  have hB : 1 ≤ B := by linarith
  have hTB : T ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hMB : M ≤ B := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hEB : E ≤ B := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨A/x₀,B^9,x₀,div_pos hA hx0,one_le_pow₀ hB,hx0,hx0c,?_⟩
  intro g n h l v hg hgv hr hx θ hθ
  let x := primitiveSaddleX g n
  let r := l+2*v
  let d := 2*g-2+l
  let N := (n:ℝ)*parentSigma g n
  let α := (5/2:ℝ)*(g:ℝ)-3/2
  let e := Real.rpow (denseEpsilon g n) α
  let Γ := Real.Gamma ((d:ℝ)+1)
  let γ := gammaWeight (complexity g 1)
  let F := markedF P g 1 x
  let Z := endpointZ x^(2*g-1)*Real.rpow (endpointRho x) (-1/2:ℝ)
  let t := truncatedMarkedF P h r θ x
  let a := markedF P 0 1 x
  let b := markedF P 0 2 x
  have hxP : 0 < x := hx0.trans hx.1
  have hxI : x ∈ Ico (0:ℝ) xCritical := ⟨hxP.le,hx.2⟩
  have hxT' : x ∈ Ioo xT xCritical := ⟨(le_max_left _ _).trans_lt hx.1,hx.2⟩
  have hxM' : x ∈ Ioo xM xCritical := ⟨((le_max_left _ _).trans (le_max_right _ _)).trans_lt hx.1,hx.2⟩
  have hxE' : x ∈ Ioo xE xCritical := ⟨((le_max_right _ _).trans (le_max_right _ _)).trans_lt hx.1,hx.2⟩
  have he : 0 ≤ e := by
    exact Real.rpow_nonneg (sub_nonneg.mpr ((div_le_one Analysis.xCritical_pos_parameter).mpr hx.2.le)) _
  have hN : 0 ≤ N := mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  have hd : complexity h r = d := by unfold d r complexity; omega
  have hd₁ : 1 ≤ complexity h r := by rw [hd]; dsimp [d]; omega
  have hΓ : 0 < Γ := Real.Gamma_pos_of_pos (by positivity)
  have hγ : 0 < γ := gammaWeight_pos _ (by unfold complexity;omega)
  have hF : 0 < F := markedF_positive_cusp_weight P g 1 (by omega)
    (by unfold Stable;omega) x hxI
  have ht₀ : 0 ≤ t := (norm_nonneg _).trans
    (EvaluationBridge.truncated_norm_le P h r hr θ x hxP.le 0 (by simpa only [norm_zero] using hxP.le))
  have hA' := hplanar x hxM'
  have ha₀ : 0 ≤ a := hA'.1
  have hb₀ : 0 ≤ b := hA'.2.2.1
  have ht : t ≤ T^d*Γ := by
    have ht' := (hcentral x hxT' h r hr hd₁ θ hθ).1.trans (hcentral x hxT' h r hr hd₁ θ hθ).2
    rw [hd] at ht'
    apply ht'.trans
    have h₄ : (4:ℝ)^(-(h:ℤ)) ≤ 1 := by
      rw [zpow_neg,zpow_natCast,inv_le_one₀]
      · exact one_le_pow₀ (by norm_num)
      · positivity
    calc
      T^d*(4:ℝ)^(-(h:ℤ))*Γ ≤ T^d*1*Γ := by gcongr
      _ = _ := by ring
  have hZ : Z ≤ E^(2*g)*e := hendpoint x hxE' g (by omega)
  have hInv : 1/F ≤ A*(4:ℝ)^g*(E^(2*g)*e)/γ := by
    apply (hparent g hg x hxI).trans
    dsimp only [F,γ] at *
    gcongr
  have hbase := GenusBridge.budget_lower l v 0 r (Fin.elim0 : Fin 0 → ℕ) x hxP.le
  have hbudget :
      N/(physicalP^r*x*allocationDivisor l v 0 Fin.elim0) ≤ N/(x*(l.factorial:ℝ)) :=
    div_le_div_of_nonneg_left hN (mul_pos hxP (by positivity)) hbase
  have hprod : a^l*b^v ≤ M^(l+v) := by
    rw [pow_add]
    exact mul_le_mul (pow_le_pow_left₀ ha₀ hA'.2.1 _) (pow_le_pow_left₀ hb₀ hA'.2.2.2 _)
      (pow_nonneg hb₀ _) (pow_nonneg (zero_le_one.trans hM) _)
  have hfac : Γ / ((l.factorial:ℝ)*γ) ≤ (2:ℝ)^(4*g+l) := no_complement_gamma g l hg
  have hpow :
      T^d*M^(l+v)*(4:ℝ)^g*E^(2*g)*(2:ℝ)^(4*g+l) ≤ (B^9)^(g+r) := by
    calc
      _ ≤ B^d*B^(l+v)*B^g*B^(2*g)*B^(4*g+l) := by
        gcongr
        all_goals linarith
      _ = B^(d+2*l+v+7*g) := by
        rcases (show d+(l+v)+g+2*g+(4*g+l) = d+2*l+v+7*g by omega) with hh
        simpa only [←pow_add] using congrArg (fun n : ℕ => B^n) hh
      _ ≤ _ := by
        rw [←pow_mul]
        apply pow_le_pow_right₀ hB
        dsimp [r,d]
        omega
  have hxp : 0 < x₀ := hx0
  have hxd : A/x ≤ A/x₀ := div_le_div_of_nonneg_left hA.le hxp hx.1.le
  have hcert :
      allocationSaddleValue P g n h l v 0 Fin.elim0 Fin.elim0 θ ≤
        (N/(x*(l.factorial:ℝ)))*((T^d*Γ)*M^(l+v))*(A*(4:ℝ)^g*(E^(2*g)*e)/γ) := by
    unfold allocationSaddleValue
    simp only [Finset.univ_eq_empty,Finset.sum_empty,Finset.prod_empty,add_zero,mul_one]
    change (N/(physicalP^r*x*allocationDivisor l v 0 Fin.elim0))*(t*a^l*b^v)/F ≤ _
    calc
      _ = (N/(physicalP^r*x*allocationDivisor l v 0 Fin.elim0))*(t*(a^l*b^v))*(1/F) := by ring
      _ ≤ _ := by gcongr
  refine hcert.trans ?_
  calc
    _ = N*(A/x)*(T^d*M^(l+v)*(4:ℝ)^g*E^(2*g)*(Γ/((l.factorial:ℝ)*γ)))*e := by ring
    _ ≤ N*(A/x₀)*(T^d*M^(l+v)*(4:ℝ)^g*E^(2*g)*(2:ℝ)^(4*g+l))*e := by gcongr
    _ ≤ N*(A/x₀)*(B^9)^(g+r)*e := by gcongr
    _ = _ := by dsimp [N,r,e,α]; ring

end WP.V5.DenseGeometry
