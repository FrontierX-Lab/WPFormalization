import Papers.WP.Proof.Critical.SupercriticalEndpointPlanar.Allocation
import Papers.WP.Proof.Critical.SupercriticalEndpointPlanar.Derivatives
import Papers.WP.Proof.Critical.SupercriticalEndpointPlanar.WeightedMoment
import Papers.WP.Proof.Critical.SupercriticalEndpointPlanar.RankTwoTilt
import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.EndpointTilt

/-! The uniform higher-rank contribution with the literal dense deficit. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.EndpointPlanar
open Set WP.Analysis WP.RandomGeometry WP.V5.DenseGeometry WP.V5.CompetingCuts

private lemma endpoint_rank_algebra (A C D Z T e n u : ℝ) (he : 0 < e) (hn : 0 < n)
    (j : ℕ) :
    C*(A*Real.sqrt e)^(j+2)*(Z/n)^(j+1)*(T*u^2/e^2)^(j+3)*D^j /
      (e^j*Real.sqrt e) =
    (C*A^2*Z*T^3)*(u^4/e^3)*(u^2/(n*e^2*Real.sqrt e))*
      ((A*Z*T*D)*(u^2/(n*e^2*Real.sqrt e)))^j := by
  have hs := Real.sqrt_pos.mpr he
  have hB : C*(A*Real.sqrt e)^2*(Z/n)*(T*u^2/e^2)^3/Real.sqrt e =
      (C*A^2*Z*T^3)*(u^4/e^3)*(u^2/(n*e^2*Real.sqrt e)) := by
    rw [mul_pow,Real.sq_sqrt he.le]
    field_simp [hn.ne',he.ne',hs.ne']
  have hRatio : (A*Real.sqrt e)*(Z/n)*(T*u^2/e^2)*D/e =
      (A*Z*T*D)*(u^2/(n*e^2*Real.sqrt e)) := by
    field_simp [hn.ne',he.ne',hs.ne']
    calc
      _ = A*Z*T*u^2*D*(Real.sqrt e)^2 := by ring
      _ = _ := by rw [Real.sq_sqrt he.le]; ring
  have hp : ((A*Real.sqrt e)*(Z/n)*(T*u^2/e^2)*D/e)^j =
      ((A*Real.sqrt e)^j*(Z/n)^j*(T*u^2/e^2)^j*D^j)/(e^j) := by
    rw [div_pow,mul_pow,mul_pow,mul_pow]
  rw [← hB,← hRatio,hp]
  simp only [pow_add (A*Real.sqrt e) j 2,pow_add (Z/n) j 1,
    pow_add (T*u^2/e^2) j 3,pow_one]
  field_simp [pow_ne_zero j he.ne',hs.ne'] <;> ring

/-- The higher-rank source estimate, with rank `r=j+3`. The base factor
is `u^6/(n ε^(11/2))` and the geometric ratio is `B u²/(n ε^(5/2))`. -/
theorem planar_higher_rank_integral_uniform (P : PsiTheory) :
    ∃ C B K c : ℝ, 0<C ∧ 0<B ∧ 2≤K ∧ 0<c ∧ ∃ g₀ : ℕ, 4≤g₀ ∧
      ∀ g n j : ℕ, g₀≤g → K*(g:ℝ)≤n → 2*(j+3)≤g →
      ∀ u ∈ Icc (0:ℝ) (c*denseEpsilon g n),
      let e := denseEpsilon g n
      let q := u^2/((n:ℝ)*e^2*Real.sqrt e)
      planarIntegralBound P g n (j+3) u ≤ C*(u^4/e^3)*q*(B*q)^j := by
  obtain ⟨A,K₁,hA,hK₁,g₁,hg₁,halloc⟩ := planar_allocation_endpoint_uniform P
  obtain ⟨M,D,x₀,hM,hD,hx₀,hx₀c,hderiv⟩ := marked_higher_endpoint P
  obtain ⟨K₂,hK₂,hsaddle⟩ := planar_saddle_deficit_uniform
  obtain ⟨K₃,hK₃,habove⟩ := GenusBridge.saddle_above x₀ hx₀ hx₀c
  obtain ⟨K₄,hK₄,hscale⟩ := dense_epsilon_uniform
  let K := max (max K₁ K₂) (max K₃ K₄)
  let Z : ℝ := max 1 xCritical
  let T : ℝ := (256*Real.pi)^2
  let C : ℝ := (3/(2*Real.pi^2))*(8*M)
  let B : ℝ := A*Z*T*(64*D)
  let c : ℝ := 1/(256*Real.pi)
  have hZ : 0 < Z := (by norm_num : (0:ℝ)<1).trans_le (le_max_left _ _)
  have hT : 0 < T := by dsimp [T]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨C*A^2*Z*T^3,B,K,c,by positivity,hB,
    hK₁.trans ((le_max_left K₁ K₂).trans (le_max_left _ _)),hc,g₁,hg₁,?_⟩
  intro g n j hg hn hr u hu
  dsimp only
  let r : ℕ := j+3
  let G := g-r+1
  let N := n+2*r-2
  let x := primitiveSaddleX G N
  let e := denseEpsilon g n
  let s := e/128
  let v := 2*Real.pi*u+s
  let z := x*Real.exp v
  let W := (3/(2*Real.pi^2))*(A*Real.sqrt e)^(r-1)
  have hG : 2≤G := by dsimp [G]; omega
  have hGg : G≤g := by dsimp [G];omega
  have hNn : n≤N := by dsimp [N];omega
  have hK₁K : K₁ ≤ K := (le_max_left K₁ K₂).trans (le_max_left _ _)
  have hK₂K : K₂ ≤ K := (le_max_right K₁ K₂).trans (le_max_left _ _)
  have hK₃K : K₃ ≤ K := (le_max_left K₃ K₄).trans (le_max_right _ _)
  have hK₄K : K₄ ≤ K := (le_max_right K₃ K₄).trans (le_max_right _ _)
  have hK₃N : K₃*(G:ℝ) ≤ N := by
    calc
      _ ≤ K₃*(g:ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hGg) hK₃.le
      _ ≤ K*(g:ℝ) := mul_le_mul_of_nonneg_right hK₃K (Nat.cast_nonneg g)
      _ ≤ n := hn
      _ ≤ N := by exact_mod_cast hNn
  obtain ⟨hn2,_,he,_,_,_⟩ := hscale g n (by omega)
    ((mul_le_mul_of_nonneg_right hK₄K (Nat.cast_nonneg _)).trans hn)
  change 0 < e at he
  have hnp : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hs : 0 < s := by dsimp [s]; positivity
  have hv0 : 0 ≤ v := by dsimp [v]; positivity [hu.1]
  have hv : v ≤ e/64 := by
    have ht := mul_le_mul_of_nonneg_left hu.2 (show 0 ≤ 2*Real.pi by positivity)
    have heq : (2*Real.pi)*(c*e)=e/128 := by dsimp [c]; field_simp [Real.pi_ne_zero] <;> ring
    rw [heq] at ht
    dsimp [v,s]
    linarith
  obtain ⟨_,hxNear⟩ := habove G N hG hK₃N
  have hx : x∈Ioo (0:ℝ) xCritical := ⟨hx₀.trans hxNear.1,hxNear.2⟩
  have hsr := hsaddle g n (r-1) (hg₁.trans hg)
    ((mul_le_mul_of_nonneg_right hK₂K (Nat.cast_nonneg _)).trans hn) (by omega)
  dsimp only at hsr
  rw [show g-(r-1)=G by dsimp [G];omega,show n+2*(r-1)=N by dsimp [N];omega] at hsr
  have hres : e/32 ≤ 1-x/xCritical := hsr.2.1
  have hvwin : v∈Icc (0:ℝ) ((1-x/xCritical)/2) := ⟨hv0,by linarith⟩
  have hz := EndpointAux.tilt_mem x₀ x v hx₀ hxNear
    (by convert hvwin using 1 <;> ring)
  have hzscale : e/64 ≤ 1-z/xCritical := by linarith only [hres,tilted_deficit_lower x v hx hvwin]
  have hz0 : 0 < z := hx₀.trans hz.1
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hAll := (halloc g n r hg
    ((mul_le_mul_of_nonneg_right hK₁K (Nat.cast_nonneg _)).trans hn) (by omega) hr).2
  have hGen := planar_weighted_integral_le_generating P g n r (by omega) x u s W
    hx.1.le hu.1 hs hW hz.2 (fun a ha hst => by simpa only [W,mul_assoc] using hAll a ha hst)
  have hrEq : r=j+3 := rfl
  have hj1 : r-1=j+2 := by dsimp [r]
  have hj2 : r-2=j+1 := by dsimp [r];omega
  let d : ℝ := 1-z/xCritical
  have hdp : 0<d := sub_pos.mpr ((div_lt_one xCritical_pos_parameter).mpr hz.2)
  have hDv := hderiv z hz j
  have hDeps : markedF P 0 r z ≤ ((8*M)*(64*D)^j*(j.factorial:ℝ))/(e^j*Real.sqrt e) := by
    apply hDv.trans
    have hdn : (e/64)^j*Real.sqrt (e/64) ≤ d^j*Real.sqrt d :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hzscale j) (Real.sqrt_le_sqrt hzscale)
        (Real.sqrt_nonneg _) (by positivity)
    have hdp' : 0<(e/64)^j*Real.sqrt (e/64) := by positivity
    calc
      _ ≤ M*D^j*(j.factorial:ℝ)/((e/64)^j*Real.sqrt (e/64)) :=
        div_le_div_of_nonneg_left (by positivity) hdp' hdn
      _ = _ := by
        rw [Real.sqrt_div he.le,show Real.sqrt (64:ℝ)=8 by norm_num,div_pow,mul_pow]
        field_simp [(Real.sqrt_pos.mpr he).ne',he.ne',show e^j ≠ 0 from pow_ne_zero _ he.ne']
  have hzS : z/((n:ℝ)+(r:ℝ)) ≤ Z/(n:ℝ) :=
    (div_le_div_of_nonneg_left hz0.le hnp (le_add_of_nonneg_right (Nat.cast_nonneg r))).trans
      (div_le_div_of_nonneg_right (hz.2.le.trans (le_max_right _ _)) hnp.le)
  have hFac : (j.factorial:ℝ) ≤ (r.factorial:ℝ) := by
    exact_mod_cast Nat.factorial_le (show j≤r by dsimp [r];omega)
  have hFacP : 0<(r.factorial:ℝ) := by positivity
  have hExp : (2*Real.pi*u/s)^(2*r) = (T*u^2/e^2)^r := by
    rw [pow_mul]
    congr 1
    dsimp [s,T]
    field_simp [he.ne']
    ring
  have hFnn : 0 ≤ markedF P 0 r z := (norm_nonneg _).trans
    (EvaluationBridge.marked_norm_le P 0 r (by omega) z ⟨hz0.le,hz.2⟩ 0
      (by simpa only [norm_zero] using hz0.le))
  change planarIntegralBound P g n r u ≤ _
  calc
    _ ≤ (W*(z/((n:ℝ)+(r:ℝ)))^(r-2)*((2*Real.pi*u/s)^(2*r)/(r.factorial:ℝ)))*
        markedF P 0 r z := hGen
    _ ≤ (W*(Z/(n:ℝ))^(r-2)*((T*u^2/e^2)^r/(r.factorial:ℝ)))*
        (((8*M)*(64*D)^j*(j.factorial:ℝ))/(e^j*Real.sqrt e)) := by
      rw [hExp]
      apply mul_le_mul _ hDeps hFnn (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hzS _) hW
    _ = (W*(Z/(n:ℝ))^(r-2)*(T*u^2/e^2)^r*((8*M)*(64*D)^j)/(e^j*Real.sqrt e))*
        ((j.factorial:ℝ)/(r.factorial:ℝ)) := by ring
    _ ≤ W*(Z/(n:ℝ))^(r-2)*(T*u^2/e^2)^r*((8*M)*(64*D)^j)/(e^j*Real.sqrt e) :=
      mul_le_of_le_one_right (by positivity) ((div_le_one hFacP).mpr hFac)
    _ = C*(A*Real.sqrt e)^(j+2)*(Z/(n:ℝ))^(j+1)*(T*u^2/e^2)^(j+3)*
        (64*D)^j/(e^j*Real.sqrt e) := by
      dsimp only [W]
      rw [hj1,hj2,hrEq]
      dsimp [C]
      ring
    _ = _ := endpoint_rank_algebra A C (64*D) Z T e n u he hnp j

end WP.V5.EndpointPlanar
