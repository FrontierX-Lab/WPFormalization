import Papers.WP.Proof.Spectral.Funnel.PrimitiveBlocks.Tail
import Papers.WP.Proof.Geometry.ActualOrientedPrimitive.OrbitalSum

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.PrimitiveBlocks
open scoped UpperHalfPlane
open WP.V5.Task2.CriticalMoving.Next WP.Geometry.HyperbolicModel.PrimitiveAxisBridge Real

/-- The source squared-unoriented Euler logarithmic-derivative term:
ALL positive repetitions n+1, with the original factor2. -/
def positiveRepetitionTerm (z x:ℝ) (n:ℕ) : ℝ :=
  2*x*exp (-z*(((n+1:ℕ):ℝ)*x))/(1-exp (-(((n+1:ℕ):ℝ)*x)))

def actualDirichletTerm (z:ℝ) (s:Waist)
    (p:Classes.Primitive (actualFunnelGroup s)×ℕ) : ℝ :=
  positiveRepetitionTerm z (Classes.length (actualFunnelGroup s) p.1) p.2

lemma exp_negative_le_half {x:ℝ} (hx:log 2 ≤ x) : exp (-x) ≤ 1/2 := by
  calc
    _  ≤  exp (-log 2) := exp_le_exp.mpr (by linarith)
    _ = 1/2 := by rw [exp_neg,exp_log (by norm_num : (0:ℝ) < 2)];norm_num

lemma repetition_exponential_sum {t x:ℝ} (_ht:0  <  t) (_hx:0  <  x) (hlog:log 2 ≤ t*x) :
    Summable (fun n:ℕ=>exp (-t*(((n+1:ℕ):ℝ)*x))) ∧
      (∑'n:ℕ,exp (-t*(((n+1:ℕ):ℝ)*x))) ≤ 2*exp (-t*x) := by
  let r:=exp (-t*x)
  have hr0:0 ≤ r := (exp_pos _).le
  have hrhalf:r ≤ 1/2 := by simpa only [r,neg_mul] using exp_negative_le_half hlog
  have hr1:r < 1 := by linarith
  have hnorm:‖r‖ < 1 := by simpa only [Real.norm_eq_abs,abs_of_nonneg hr0] using hr1
  have hg:Summable (fun n:ℕ=>r^n) := (hasSum_geometric_of_norm_lt_one hnorm).summable
  have hp:Summable (fun n:ℕ=>r^(n+1)) := by
    simpa only [pow_succ] using hg.mul_right r
  have heq:(fun n:ℕ=>exp (-t*(((n+1:ℕ):ℝ)*x)))=(fun n=>r^(n+1)) := by
    funext n
    dsimp [r]
    rw [←exp_nat_mul]
    congr 1
    ring
  rw [heq]
  refine ⟨hp,?_⟩
  have hts:(∑'n:ℕ,r^(n+1))=r/(1-r) := by
    simp only [pow_succ]
    rw [hg.tsum_mul_right r,tsum_geometric_of_norm_lt_one hnorm]
    ring
  rw [hts]
  change r/(1-r) ≤ 2*r
  apply (div_le_iff₀ (by linarith : 0  <  1-r)).mpr
  have hh:=mul_nonneg hr0 (show 0 ≤ 1-2*r by linarith)
  nlinarith

lemma positive_repetition_term_nonneg {z x:ℝ} (hx:0  <  x) (n:ℕ) :
    0 ≤ positiveRepetitionTerm z x n := by
  have hn:(1:ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast (Nat.succ_pos n)
  have hu:0  <  ((n+1:ℕ):ℝ)*x := mul_pos (by linarith) hx
  have he:exp (-(((n+1:ℕ):ℝ)*x)) < 1 := exp_lt_one_iff.mpr (by linarith)
  exact div_nonneg (mul_nonneg (by linarith) (exp_pos _).le) (by linarith)

lemma positive_repetition_term_bound {z t x:ℝ} (htz:t  <  z) (hx:0  <  x)
    (hlog:log 2 ≤ x) (n:ℕ) :
    positiveRepetitionTerm z x n ≤ (4/(z-t))*exp (-t*(((n+1:ℕ):ℝ)*x)) := by
  let u:=((n+1:ℕ):ℝ)*x
  have hn:(1:ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast (Nat.succ_pos n)
  have hxu:x ≤ u := by dsimp [u];nlinarith
  have hd:0  <  z-t := by linarith
  have hden:1/2 ≤ 1-exp (-u) := by have hh:=exp_negative_le_half (hlog.trans hxu);linarith
  have hp:(z-t)*x ≤ exp ((z-t)*u) := by
    have he:=add_one_le_exp ((z-t)*u)
    nlinarith
  have hpe:=mul_le_mul_of_nonneg_right hp (exp_pos (-z*u)).le
  rw [←exp_add] at hpe
  have heq:(z-t)*u+(-z*u)=-t*u := by ring
  rw [heq] at hpe
  have hxexp:x*exp (-z*u) ≤ exp (-t*u)/(z-t) := by
    apply (le_div_iff₀ hd).mpr
    nlinarith
  change 2*x*exp (-z*u)/(1-exp (-u)) ≤ (4/(z-t))*exp (-t*u)
  have hle:2*x*exp (-z*u)/(1-exp (-u)) ≤ 4*(x*exp (-z*u)) := by
    apply (div_le_iff₀ (by linarith : 0  <  1-exp (-u))).mpr
    have hh:=mul_nonneg (mul_nonneg hx.le (exp_pos (-z*u)).le) (show 0 ≤ 2*(1-exp (-u))-1 by linarith)
    nlinarith
  calc
    _  ≤  4*(x*exp (-z*u)) := hle
    _  ≤  4*(exp (-t*u)/(z-t)) := mul_le_mul_of_nonneg_left hxexp (by norm_num)
    _ = _ := by ring

lemma positive_repetition_sum {z t x:ℝ} (ht:0  <  t) (htz:t  <  z) (hx:0  <  x)
    (hxlog:log 2 ≤ x) (htlog:log 2 ≤ t*x) :
    Summable (positiveRepetitionTerm z x) ∧
      (∑'n:ℕ,positiveRepetitionTerm z x n) ≤ (8/(z-t))*exp (-t*x) := by
  have he:=repetition_exponential_sum ht hx htlog
  have hc:0 ≤ 4/(z-t) := div_nonneg (by norm_num) (by linarith)
  have hmajor:=he.1.mul_left (4/(z-t))
  have hsum:=hmajor.of_nonneg_of_le (positive_repetition_term_nonneg hx)
    (positive_repetition_term_bound htz hx hxlog)
  refine ⟨hsum,?_⟩
  calc
    _  ≤  ∑'n:ℕ,(4/(z-t))*exp (-t*(((n+1:ℕ):ℝ)*x)) :=
      hsum.tsum_le_tsum (positive_repetition_term_bound htz hx hxlog) hmajor
    _ = (4/(z-t))*(∑'n:ℕ,exp (-t*(((n+1:ℕ):ℝ)*x))) := he.1.tsum_mul_left _
    _  ≤  (4/(z-t))*(2*exp (-t*x)) := mul_le_mul_of_nonneg_left he.2 hc
    _ = _ := by ring

/-- TRUE all-positive-repetition actual Euler Dirichlet tail. The exponent
loss t in (1/2,z) absorbs the ORIGINAL period factor; no repetition or
orientation factor is dropped, and no summability/count/error input is used. -/
theorem actual_dirichlet_uniform_tail (z:ℝ) (hz:1/2  <  z) :
    ∃t S C:ℝ,1/2  <  t ∧ t  <  z ∧ 0  <  S ∧ 0  <  C ∧ ∀s:Waist,S ≤ s.val →
      Summable (actualDirichletTerm z s) ∧
      (∑'p:Classes.Primitive (actualFunnelGroup s)×ℕ,actualDirichletTerm z s p) ≤ C*exp (-t*s.val) := by
  let t:ℝ:=(z+1/2)/2
  have ht:1/2  <  t := by dsimp [t];linarith
  have htz:t  <  z := by dsimp [t];linarith
  have ht0:0  <  t := by linarith
  obtain ⟨S0,C0,hS0,hC0,hP⟩ := actual_primitive_uniform_exponential_tail t ht
  let S:=max S0 (max (log 2) (log 2/t))
  let C:ℝ:=(8/(z-t))*C0
  have hfac:0  <  8/(z-t) := div_pos (by norm_num) (by linarith)
  refine ⟨t,S,C,ht,htz,lt_of_lt_of_le hS0 (le_max_left _ _),mul_pos hfac hC0,?_⟩
  intro s hs
  have hs0:S0 ≤ s.val := (le_max_left _ _).trans hs
  have hslog:log 2 ≤ s.val := (le_max_left _ _).trans ((le_max_right _ _).trans hs)
  have hstlog:log 2 ≤ t*s.val := by
    have hh:log 2/t ≤ s.val := (le_max_right _ _).trans ((le_max_right _ _).trans hs)
    have hm:log 2 ≤ s.val*t := (div_le_iff₀ ht0).mp hh
    nlinarith
  have hprim:=hP s hs0
  have hi (a:Classes.Primitive (actualFunnelGroup s)) :
      Summable (positiveRepetitionTerm z (Classes.length (actualFunnelGroup s) a)) ∧
      (∑'n:ℕ,positiveRepetitionTerm z (Classes.length (actualFunnelGroup s) a) n) ≤
        (8/(z-t))*exp (-t*Classes.length (actualFunnelGroup s) a) := by
    have hl:=actual_primitive_length_ge_waist s a
    apply positive_repetition_sum ht0 htz (Classes.length_pos _ a) (hslog.trans hl)
    exact hstlog.trans (mul_le_mul_of_nonneg_left hl ht0.le)
  have hn (p:Classes.Primitive (actualFunnelGroup s)×ℕ):0 ≤ actualDirichletTerm z s p :=
    positive_repetition_term_nonneg (Classes.length_pos _ p.1) p.2
  have hout := (hprim.1.mul_left (8/(z-t))).of_nonneg_of_le
    (fun a=>tsum_nonneg (positive_repetition_term_nonneg (Classes.length_pos _ a))) (fun a=>(hi a).2)
  have hall := (summable_prod_of_nonneg hn).mpr ⟨fun a=>(hi a).1,hout⟩
  refine ⟨hall,?_⟩
  rw [hall.tsum_prod]
  calc
    _  ≤  ∑'a:Classes.Primitive (actualFunnelGroup s),(8/(z-t))*exp (-t*Classes.length (actualFunnelGroup s) a) :=
      hout.tsum_le_tsum (fun a=>(hi a).2) (hprim.1.mul_left _)
    _ = (8/(z-t))*(∑'a:Classes.Primitive (actualFunnelGroup s),exp (-t*Classes.length (actualFunnelGroup s) a)) :=
      hprim.1.tsum_mul_left _
    _  ≤  (8/(z-t))*(C0*exp (-t*s.val)) := mul_le_mul_of_nonneg_left hprim.2 hfac.le
    _ = _ := by dsimp [C];ring

/-- The genuine oriented primitive/repetition term, with its OWN original
period rather than a comment interpreting an unoriented factor2. -/
def actualOrientedDirichletTerm (z:ℝ) (s:Waist)
    (p:WP.Geometry.ActualOrientedPrimitive.Primitive (actualFunnelGroup s)×ℕ) : ℝ :=
  let x:=WP.Geometry.ActualOrientedPrimitive.length (actualFunnelGroup s) p.1
  x*exp (-z*(((p.2+1:ℕ):ℝ)*x))/(1-exp (-(((p.2+1:ℕ):ℝ)*x)))

lemma actual_oriented_term_norm_half (z:ℝ) (s:Waist)
    (p:WP.Geometry.ActualOrientedPrimitive.Primitive (actualFunnelGroup s)×ℕ) :
    ‖((actualDirichletTerm z s (WP.Geometry.ActualOrientedPrimitive.forget (actualFunnelGroup s) p.1,p.2):ℝ):ℂ)/2‖=
      actualOrientedDirichletTerm z s p := by
  have hn:=positive_repetition_term_nonneg
    (Classes.length_pos (actualFunnelGroup s)
      (WP.Geometry.ActualOrientedPrimitive.forget (actualFunnelGroup s) p.1)) p.2 (z:=z)
  change 0 ≤ actualDirichletTerm z s (WP.Geometry.ActualOrientedPrimitive.forget (actualFunnelGroup s) p.1,p.2) at hn
  have htwo:‖(2:ℂ)‖=(2:ℝ) := by norm_num
  rw [norm_div,htwo,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn]
  unfold actualDirichletTerm actualOrientedDirichletTerm positiveRepetitionTerm
    WP.Geometry.ActualOrientedPrimitive.length
  ring

/-- The same uniform bound for the GENUINE oriented double series, obtained
from the existing actual two-sheet equivalence AFTER absolute convergence.
No infinite-area finite-area heat or compact-cutoff specialization is used. -/
theorem actual_oriented_dirichlet_uniform_tail (z:ℝ) (hz:1/2 < z) :
    ∃t S C:ℝ,1/2 < t ∧ t < z ∧ 0 < S ∧ 0 < C ∧ ∀s:Waist,S ≤ s.val →
      Summable (actualOrientedDirichletTerm z s) ∧
      (∑'p:WP.Geometry.ActualOrientedPrimitive.Primitive (actualFunnelGroup s)×ℕ,
        actualOrientedDirichletTerm z s p) ≤ C*exp (-t*s.val) := by
  obtain ⟨t,S,C,ht,htz,hS,hC,hbound⟩ := actual_dirichlet_uniform_tail z hz
  refine ⟨t,S,C,ht,htz,hS,hC,?_⟩
  intro s hs
  let : IsCancelSMul (actualFunnelGroup s) ℍ :=
    WP.V5.Spectral.FunnelPingPongProof.twoParabolicSLGroup_free _
      (WP.V5.Spectral.FunnelPingPongProof.source_waist_parameter_gt_two s.val s.property)
  have hb:=hbound s hs
  let f:(Classes.Primitive (actualFunnelGroup s)×ℕ)→ℂ:=fun p=>(actualDirichletTerm z s p:ℂ)
  have hnorm:(fun p=>‖f p‖)=actualDirichletTerm z s := by
    funext p
    change ‖(actualDirichletTerm z s p:ℂ)‖=actualDirichletTerm z s p
    rw [Complex.norm_real,Real.norm_eq_abs]
    have hn:0 ≤ actualDirichletTerm z s p :=
      positive_repetition_term_nonneg (Classes.length_pos _ p.1) p.2
    exact abs_of_nonneg hn
  have hf:Summable (fun p=>‖f p‖) := by rw [hnorm];exact hb.1
  have hsum:=WP.Geometry.ActualOrientedPrimitive.summable_half_forget (actualFunnelGroup s) f hf
  have heq:=WP.Geometry.ActualOrientedPrimitive.tsum_norm_half_forget_eq (actualFunnelGroup s) f hf
  have he:(fun p:WP.Geometry.ActualOrientedPrimitive.Primitive (actualFunnelGroup s)×ℕ=>
      ‖f (WP.Geometry.ActualOrientedPrimitive.forget (actualFunnelGroup s) p.1,p.2)/2‖)=
        actualOrientedDirichletTerm z s := by
    funext p
    exact actual_oriented_term_norm_half z s p
  rw [he] at hsum
  rw [he,hnorm] at heq
  exact ⟨hsum,heq.trans_le hb.2⟩

/-- Literal denominator-free summand in the source long-waist integral. -/
def actualPaperTailTerm (z:ℝ) (s:Waist)
    (p:WP.Geometry.ActualOrientedPrimitive.Primitive (actualFunnelGroup s)×ℕ) : ℝ :=
  let x:=WP.Geometry.ActualOrientedPrimitive.length (actualFunnelGroup s) p.1
  x*exp (-z*(((p.2+1:ℕ):ℝ)*x))

/-- EXACT original oriented/repeated integrand has a true uniform
exponential majorant. Waist-variable measurability/integration is NOT
assumed or claimed by this pointwise estimate. -/
theorem actual_paper_repetition_uniform_tail (z:ℝ) (hz:1/2 < z) :
    ∃t S C:ℝ,1/2 < t ∧ t < z ∧ 0 < S ∧ 0 < C ∧ ∀s:Waist,S ≤ s.val →
      Summable (actualPaperTailTerm z s) ∧
      (∑'p:WP.Geometry.ActualOrientedPrimitive.Primitive (actualFunnelGroup s)×ℕ,
        actualPaperTailTerm z s p) ≤ C*exp (-t*s.val) := by
  obtain ⟨t,S,C,ht,htz,hS,hC,hbound⟩ := actual_oriented_dirichlet_uniform_tail z hz
  refine ⟨t,S,C,ht,htz,hS,hC,?_⟩
  intro s hs
  have hb:=hbound s hs
  have hnonneg (p:WP.Geometry.ActualOrientedPrimitive.Primitive (actualFunnelGroup s)×ℕ):
      0 ≤ actualPaperTailTerm z s p :=
    mul_nonneg (WP.Geometry.ActualOrientedPrimitive.length_pos _ p.1).le (exp_pos _).le
  have hle (p:WP.Geometry.ActualOrientedPrimitive.Primitive (actualFunnelGroup s)×ℕ):
      actualPaperTailTerm z s p ≤ actualOrientedDirichletTerm z s p := by
    let x:=WP.Geometry.ActualOrientedPrimitive.length (actualFunnelGroup s) p.1
    have hx:0 < x := WP.Geometry.ActualOrientedPrimitive.length_pos _ p.1
    have hn:(1:ℝ) ≤ ((p.2+1:ℕ):ℝ) := by exact_mod_cast (Nat.succ_pos p.2)
    have hu:0 < ((p.2+1:ℕ):ℝ)*x := mul_pos (by linarith) hx
    have hd:0 < 1-exp (-(((p.2+1:ℕ):ℝ)*x)) := by
      have hh:=exp_lt_one_iff.mpr (show -(((p.2+1:ℕ):ℝ)*x) < 0 by linarith)
      linarith
    change x*exp (-z*(((p.2+1:ℕ):ℝ)*x)) ≤
      (x*exp (-z*(((p.2+1:ℕ):ℝ)*x)))/(1-exp (-(((p.2+1:ℕ):ℝ)*x)))
    apply (le_div_iff₀ hd).mpr
    have hh:1-exp (-(((p.2+1:ℕ):ℝ)*x)) ≤ 1 := by linarith [exp_pos (-(((p.2+1:ℕ):ℝ)*x))]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hh
      (mul_nonneg hx.le (exp_pos (-z*(((p.2+1:ℕ):ℝ)*x))).le)
  have hsum:=hb.1.of_nonneg_of_le hnonneg hle
  exact ⟨hsum,(hsum.tsum_le_tsum hle hb.1).trans hb.2⟩

end WP.V5.Spectral.PrimitiveBlocks
