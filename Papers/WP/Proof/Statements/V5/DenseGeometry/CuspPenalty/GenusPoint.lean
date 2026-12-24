import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.GenusEndpoint
import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.GenusFactorials
import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.GenusWindow
import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.CentralProof

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace WP.V5.DenseGeometry.GenusBridge
open Set Finset WP.RandomGeometry WP.TightSeparating
open WP.V5.Stage1.StableGenusGamma WP.V5.Stage1.StableParentProfile

/-- The entire original finite genus sum at an actual primitive saddle in
one fixed physical interval. Every analytic/Gamma input is a proved producer. -/
private theorem point_bound_aux (P : PsiTheory) (retainRatio : Bool) :
    ∃ C x₀ : ℝ, 0 < C ∧ 0 < x₀ ∧ x₀ < xCritical ∧ ∀ g n : ℕ, 2 ≤ g →
      primitiveSaddleX g n ∈ Ioo x₀ xCritical →
      ∀ h l v w : ℕ, 1 ≤ w → ∀ p : Fin w → ℕ, (∀i,1 ≤ p i) →
      1 ≤ complexity h (l+2*v+∑i,p i) → ∀ theta ∈ Icc (0 : ℝ) 1,
      allocationGenusSum P g n h l v w p theta ≤
        C*(n : ℝ)*parentSigma g n*C^(l+2*v+(∑i,p i)+h) *
          Real.rpow (denseEpsilon g n)
            ((5/2 : ℝ)*((h : ℝ)+(v : ℝ))+(3/2 : ℝ)*(((∑i,p i : ℕ) : ℝ)-1)) *
          (if retainRatio then cuspPenaltyFactorialRatio l (2*(h+v)+∑i,p i) (2*g-2) w else 1) := by
  obtain ⟨T,xT,hT,hxT,hxTc,hcentral⟩ := cusp_penalty_central_proved P
  obtain ⟨M,xM,hM,hxM,hxMc,hplanar⟩ := planar_bounds P
  obtain ⟨E,xE,hE,hxE,hxEc,hendpoint⟩ := endpoint_profile
  obtain ⟨A,U,hA,hU,hparent⟩ := actual_parent_gamma_profile P
  let x₀ := max xT (max xM xE)
  have hx0 : 0 < x₀ := hxT.trans_le (le_max_left _ _)
  have hx0c : x₀ < xCritical := max_lt_iff.mpr ⟨hxTc,max_lt_iff.mpr ⟨hxMc,hxEc⟩⟩
  let B := max (4 : ℝ) (max T (max M (max U E)))
  have hB4 : 4 ≤ B := le_max_left _ _
  have hB0 : 0 ≤ B := by linarith
  have hB1 : 1 ≤ B := by linarith
  have hTB : T ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hMB : M ≤ B := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hUB : U ≤ B := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hEB : E ≤ B := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  let C := max (B^9) (A/x₀)
  have hCB : B^9 ≤ C := le_max_left _ _
  have hCA : A/x₀ ≤ C := le_max_right _ _
  have hC : 0 < C := (pow_pos (by linarith : 0<B) 9).trans_le hCB
  refine ⟨C,x₀,hC,hx0,hx0c,?_⟩
  intro g n hg hx h l v w hw p hp hd theta htheta
  let x := primitiveSaddleX g n
  let r := l+2*v+∑i,p i
  let d := complexity h r
  let q := 2*(h+v)+∑i,p i
  let ns := (n : ℝ)*parentSigma g n
  let ep := Real.rpow (denseEpsilon g n)
    ((5/2 : ℝ)*((h : ℝ)+(v : ℝ))+(3/2 : ℝ)*(((∑i,p i : ℕ) : ℝ)-1))
  let R := if retainRatio then cuspPenaltyFactorialRatio l q (2*g-2) w else 1
  have hR : 0 ≤ R := by
    unfold R
    split
    · unfold cuspPenaltyFactorialRatio
      positivity
    · norm_num
  have hxp : 0 < x := hx0.trans hx.1
  have hxI : x ∈ Ico (0 : ℝ) xCritical := ⟨hxp.le,hx.2⟩
  have hns : 0 ≤ ns := mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  have heps : 0 < denseEpsilon g n := sub_pos.mpr ((div_lt_one Analysis.xCritical_pos_parameter).mpr hx.2)
  have hep : 0 < ep := Real.rpow_pos_of_pos heps _
  have hwp := marking_sum_ge w p hp
  have hr : 1 ≤ r := by dsimp [r];omega
  have hxT' : x ∈ Ioo xT xCritical := ⟨(le_max_left _ _).trans_lt hx.1,hx.2⟩
  have hxM' : x ∈ Ioo xM xCritical := ⟨((le_max_left _ _).trans (le_max_right _ _)).trans_lt hx.1,hx.2⟩
  have hxE' : x ∈ Ioo xE xCritical := ⟨((le_max_right _ _).trans (le_max_right _ _)).trans_lt hx.1,hx.2⟩
  have hc := hcentral x hxT' h r hr hd theta htheta
  have ht : truncatedMarkedF P h r theta x ≤ T^d*(4 : ℝ)^(-(h : ℤ))*Real.Gamma ((d : ℝ)+1) := hc.1.trans hc.2
  have hpl := hplanar x hxM'
  have hF10 := hpl.1
  have hF1M := hpl.2.1
  have hF20 := hpl.2.2.1
  have hF2M := hpl.2.2.2
  have ht0 : 0 ≤ truncatedMarkedF P h r theta x := (norm_nonneg _).trans
    (EvaluationBridge.truncated_norm_le P h r hr theta x hxp.le 0 (by simpa only [norm_zero] using hxp.le))
  have hF : 0 < markedF P g 1 x := markedF_positive_cusp_weight P g 1 (by omega)
    (by unfold Stable;omega) x hxI
  let cond := fun a : Fin w → Fin (g+1) =>
    (∀i,1 ≤ complexity (a i).val (p i)) ∧ g+l+v+w=h+(∑i,(a i).val)+r
  let S := Finset.univ.filter cond
  by_cases hS : S.Nonempty
  · obtain ⟨a,ha⟩ := hS
    have has := (Finset.mem_filter.mp ha).2
    let N := ∑i,(a i).val
    have hEuler : g+l+v+w=h+N+r := has.2
    have hDw : w ≤ totalComplexity w N p := admissible_total_ge g w p a has.1
    have halloc := allocation_sum_le P g n h l v w N p (by omega) hp hr hEuler theta ⟨hxp,hx.2⟩
    have hpbound := hparent g w N p (by omega) hp x hxI
    have hept := hendpoint x hxE' g h l v w N hg hw p hp hEuler hDw
    have hEP : (4 : ℝ)^(-(h : ℤ))*endpointFactor g w N p x ≤ (4 : ℝ)^r*E^(h+r)*ep := by
      simpa only [r,ep,denseEpsilon,x] using hept
    have hGG : (Real.Gamma ((d : ℝ)+1)/(l.factorial : ℝ))*
        (genusGammaSum w N p/gammaWeight (complexity g 1)) ≤ (2 : ℝ)^(d+q+w)*(3 : ℝ)^w*R := by
      by_cases hex : retainRatio
      · rw [show R = cuspPenaltyFactorialRatio l q (2*g-2) w by dsimp [R]; rw [ite_eq_left hex]]
        refine (central_gamma_factorial_bound g h l v w N p hg hw hp hd hEuler hDw).trans ?_
        have hpow : (2:ℝ)^(q+w) ≤ (2:ℝ)^(d+q+w) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (by positivity)) (by
          unfold cuspPenaltyFactorialRatio
          positivity)
      · rw [show R=1 by dsimp [R]; rw [ite_eq_right hex],mul_one]
        exact central_gamma_bound g h l v w N p hg hw hp hd hEuler hDw
    have hstable0 : 0 ≤ stableGenusValue P w N p x := by
      unfold stableGenusValue
      apply Finset.sum_nonneg
      intro b hb
      exact Finset.prod_nonneg (fun i _ => (markedF_positive_cusp_weight P (b i) (p i) (hp i)
        (((mem_stableGenusAllocations w N p b).mp hb).2 i) x hxI).le)
    have hGG0 : 0 ≤ genusGammaSum w N p := by
      unfold genusGammaSum
      apply Finset.sum_nonneg
      intro b hb
      exact Finset.prod_nonneg (fun i _ => (gammaWeight_pos _ (by
        have hi := ((mem_stableGenusAllocations w N p b).mp hb).2 i
        unfold Stable complexity at *
        omega)).le)
    have hgp : 0 < gammaWeight (complexity g 1) := gammaWeight_pos _ (by unfold complexity;omega)
    have hGcp : 0 < Real.Gamma ((d : ℝ)+1) := Real.Gamma_pos_of_pos (by positivity)
    have hDiv : 0 < allocationDivisor l v w p := by unfold allocationDivisor;positivity
    have hP : 0 < physicalP := lt_of_lt_of_le zero_lt_one physicalP_ge_one
    have hpre := div_le_div_of_nonneg_left hns (mul_pos hxp (show (0 : ℝ)<l.factorial by positivity))
      (budget_lower l v w r p x hxp.le)
    let Pref := ns/(physicalP^r*x*allocationDivisor l v w p) *
      truncatedMarkedF P h r theta x * markedF P 0 1 x^l * markedF P 0 2 x^v
    let V := ns/x*T^d*(4 : ℝ)^(-(h : ℤ))*Real.Gamma ((d : ℝ)+1)*M^(l+v)/(l.factorial : ℝ)
    have hV0 : 0 ≤ V := by dsimp only [V];positivity
    have hPref : Pref ≤ V := by
      calc
        _ ≤ (ns/(x*(l.factorial : ℝ))) * (T^d*(4 : ℝ)^(-(h : ℤ))*Real.Gamma ((d : ℝ)+1))*M^l*M^v := by
          dsimp only [Pref]
          gcongr
        _ = _ := by dsimp only [V];rw [pow_add];ring
    have hmain : allocationGenusSum P g n h l v w p theta ≤
        ns*(A/x)*T^d*M^(l+v)*U^w*((4 : ℝ)^(-(h : ℤ))*endpointFactor g w N p x)*
          ((Real.Gamma ((d : ℝ)+1)/(l.factorial : ℝ))*(genusGammaSum w N p/gammaWeight (complexity g 1))) := by
      calc
        _ ≤ Pref*(stableGenusValue P w N p x/markedF P g 1 x) := halloc
        _ ≤ V*(A*U^w*endpointFactor g w N p x*(genusGammaSum w N p/gammaWeight (complexity g 1))) :=
          mul_le_mul hPref hpbound (div_nonneg hstable0 hF.le) hV0
        _ = _ := by dsimp only [V];ring
    have hGammaBlock0 : 0 ≤ (Real.Gamma ((d : ℝ)+1)/(l.factorial : ℝ))*(genusGammaSum w N p/gammaWeight (complexity g 1)) :=
      mul_nonneg (div_nonneg hGcp.le (by positivity)) (div_nonneg hGG0 hgp.le)
    have hProduct := coarse_powers B T M U E hB4 hT.le (by linarith) hU.le hE.le hTB hMB hUB hEB
      h r d q l v w (by dsimp [d];unfold complexity;omega)
      (by dsimp [q,r];omega) (by dsimp [r];omega) (by dsimp [r];omega)
    have hAx : A/x ≤ C := (div_le_div_of_nonneg_left hA.le hx0 hx.1.le).trans hCA
    calc
      _ ≤ ns*(A/x)*T^d*M^(l+v)*U^w*((4 : ℝ)^r*E^(h+r)*ep)*((2 : ℝ)^(d+q+w)*(3 : ℝ)^w*R) := by
        apply hmain.trans
        gcongr
      _ = ns*(A/x)*(T^d*M^(l+v)*U^w*(4 : ℝ)^r*E^(h+r)*(2 : ℝ)^(d+q+w)*(3 : ℝ)^w)*ep*R := by ring
      _ ≤ ns*(A/x)*(B^9)^(r+h)*ep*R := by gcongr
      _ ≤ C*ns*C^(r+h)*ep*R := by
        calc
          _ ≤ ns*C*C^(r+h)*ep*R := by gcongr
          _ = _ := by ring
      _ = _ := by dsimp only [ns,ep,r,R,q];ring
  · have hzero : allocationGenusSum P g n h l v w p theta=0 := by
      unfold allocationGenusSum
      apply Finset.sum_eq_zero
      intro a _
      have hn : ¬cond a := by
        intro hc
        exact hS ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ a,hc⟩⟩
      exact ite_eq_right hn
    rw [hzero]
    change 0 ≤ C*(n : ℝ)*parentSigma g n*C^(r+h)*ep*R
    have hs0 : 0 ≤ parentSigma g n := Real.sqrt_nonneg _
    positivity

/-- The original coarse interior genus bound, used in the large-r sector. -/
theorem point_bound (P : PsiTheory) :
    ∃ C x₀ : ℝ, 0 < C ∧ 0 < x₀ ∧ x₀ < xCritical ∧ ∀ g n : ℕ, 2 ≤ g →
      primitiveSaddleX g n ∈ Ioo x₀ xCritical →
      ∀ h l v w : ℕ, 1 ≤ w → ∀ p : Fin w → ℕ, (∀i,1 ≤ p i) →
      1 ≤ complexity h (l+2*v+∑i,p i) → ∀ theta ∈ Icc (0 : ℝ) 1,
      allocationGenusSum P g n h l v w p theta ≤
        C*(n : ℝ)*parentSigma g n*C^(l+2*v+(∑i,p i)+h) *
          Real.rpow (denseEpsilon g n)
            ((5/2 : ℝ)*((h : ℝ)+(v : ℝ))+(3/2 : ℝ)*(((∑i,p i : ℕ) : ℝ)-1)) := by
  simpa using point_bound_aux P false

/-- The same original parent and exterior genus sum, with the exact
factorial ratio retained before applying the small-boundary rows. -/
theorem point_bound_exact (P : PsiTheory) :
    ∃ C x₀ : ℝ, 0 < C ∧ 0 < x₀ ∧ x₀ < xCritical ∧ ∀ g n : ℕ, 2 ≤ g →
      primitiveSaddleX g n ∈ Ioo x₀ xCritical →
      ∀ h l v w : ℕ, 1 ≤ w → ∀ p : Fin w → ℕ, (∀i,1 ≤ p i) →
      1 ≤ complexity h (l+2*v+∑i,p i) → ∀ theta ∈ Icc (0 : ℝ) 1,
      allocationGenusSum P g n h l v w p theta ≤
        C*(n : ℝ)*parentSigma g n*C^(l+2*v+(∑i,p i)+h) *
          Real.rpow (denseEpsilon g n)
            ((5/2 : ℝ)*((h : ℝ)+(v : ℝ))+(3/2 : ℝ)*(((∑i,p i : ℕ) : ℝ)-1)) *
          cuspPenaltyFactorialRatio l (2*(h+v)+∑i,p i) (2*g-2) w := by
  simpa using point_bound_aux P true

end WP.V5.DenseGeometry.GenusBridge
