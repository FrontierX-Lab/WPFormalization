import Papers.WP.Proof.Spectral.Huang.SplitFiniteExpansion
import Papers.WP.Proof.Spectral.Huang.Identification.FixedAllTailBoundsActual
import Papers.WP.Proof.Spectral.Huang.Identification.DirectLimit.FinitePrefix
import Papers.WP.Proof.Spectral.Huang.OrbitalLimit

/-! Identification of the split coefficients by uniqueness of the inverse-genus
limits of the original expectation. No choice of expansion enters the limit. -/
noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral.RecordsProof
open WP WP.External RetainedProof CriticalCountProof DirectLimitIdentification
open CoefficientIdentification Filter Finset Real
open scoped _root_.Topology

private lemma split_genus_tendsto : Tendsto (fun i : ℕ => ((i+3:ℕ):ℝ)) atTop atTop := by
  exact tendsto_atTop_mono (fun i => by exact_mod_cast (Nat.le_add_right i 3))
    (tendsto_natCast_atTop_atTop (R:=ℝ))

def splitOrbitalSeries {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    {H:HyperbolicCurveGeometry.{u,v,w} G}(A:HuangCarrierGeometry G H)
    (n R:ℕ)(f:ℝ→ℝ)(T:ℝ)(j:ℕ) : ℝ :=
  if j=0 then huangLeadingOrbital f else splitFiniteCoefficient G A n R j f T

private lemma real_series_range_sum (a:ℕ→ℝ)(ω x:ℝ)(R:ℕ) :
    (∑j∈range (R+1),(if j=0 then ω else a j)/x^j)=ω+∑j∈Icc 1 R,a j/x^j := by
  have hs:range (R+1)=insert 0 (Icc 1 R):=by ext j;simp only [mem_range,mem_insert,mem_Icc];omega
  rw [hs,sum_insert (by simp)]
  simp only [pow_zero,div_one]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [ite_eq_right (show j≠0 by have h:=(mem_Icc.mp hj).1;omega)]

lemma split_orbital_series_sum {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    {H:HyperbolicCurveGeometry.{u,v,w} G}(A:HuangCarrierGeometry G H)(n R:ℕ)(f:ℝ→ℝ)(T x:ℝ) :
    (∑j∈range (R+1),splitOrbitalSeries G A n R f T j/x^j)=
      huangLeadingOrbital f+∑j∈Icc 1 R,splitFiniteCoefficient G A n R j f T/x^j :=
  real_series_range_sum _ _ _ _

private lemma whole_carrier_cutoff_eventually (n:ℕ)(T:ℝ) :
    ∀ᶠg:ℕ in atTop,T<Real.pi*((g:ℝ)-1+(n:ℝ)/2) := by
  have he:∀ᶠg:ℕ in atTop,T/Real.pi+1<(g:ℝ):=
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop _)
  filter_upwards [he] with g hg
  have hh:T/Real.pi<(g:ℝ)-1+(n:ℝ)/2:=by nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  have h:=(div_lt_iff₀ Real.pi_pos).mp hh
  simpa only [mul_comm] using h

/-- Actual fixed-order inverse-genus remainder of the literal finite coefficient
vector, obtained from the genuinely proved fixed-n raw tails. -/
theorem split_fixed_remainder {P:PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P)(H:HyperbolicCurveGeometry.{u,v,w} G)(A:HuangCarrierGeometry G H)
    (hw : WeightedEdgeControl A longPart)
    (n R:ℕ)(f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B) :
    ∃D:ℝ,0<D ∧ ∃g₀:ℕ,∀g≥g₀,0<(g:ℝ) ∧
      |huangOrbitalExpectation G H g n f T-∑j∈range (R+1),splitOrbitalSeries G A n R f T j/(g:ℝ)^j| ≤
        D/(g:ℝ)^(R+1) := by
  obtain ⟨C,hC,hmain⟩:=split_finite_orbital G H A hw
  obtain ⟨K,hK,htail⟩:=actual_fixed_tail_bounds P G n R T hf.1
  let ρ:=huangOrder R T
  let V:ℝ:=((C*ρ:ℕ):ℝ)^(C*ρ)
  let D:ℝ:=(K+(n+1:ℝ)^(R+2)*V)*V*exp (3*T)*B
  have hB:=hf.2.1
  have hD:0 ≤ D:=by dsimp [D,V];positivity
  have hdom:∀ᶠg:ℕ in atTop,((C*ρ:ℕ):ℝ)^C*(n+1:ℝ) ≤ (g:ℝ):=
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop _)
  have he:∀ᶠg:ℕ in atTop,0<(g:ℝ) ∧
      |huangOrbitalExpectation G H g n f T-∑j∈range (R+1),splitOrbitalSeries G A n R f T j/(g:ℝ)^j| ≤
        (D+1)/(g:ℝ)^(R+1):=by
    filter_upwards [htail,hdom,eventually_ge_atTop (R+3),whole_carrier_cutoff_eventually n T] with g ht hd hg hw
    have hg3:3 ≤ g:=by omega
    have hN:2*R<ambientFactorialIndex g n:=by unfold ambientFactorialIndex;omega
    have hE:0 ≤ K/(g:ℝ)^(R+1):=by positivity
    have hh:=hmain g n R f T B (K/(g:ℝ)^(R+1)) hg3 hf hd hN hw hE ht.1 ht.2
    refine ⟨by exact_mod_cast (show 0<g by omega),?_⟩
    rw [split_orbital_series_sum]
    calc
      _ = |huangOrbitalExpectation G H g n f T-huangLeadingOrbital f-
          ∑j∈Icc 1 R,splitFiniteCoefficient G A n R j f T/(g:ℝ)^j|:=by congr 1;ring
      _ ≤ (K/(g:ℝ)^(R+1)+(n+1:ℝ)^(R+2)/(g:ℝ)^(R+1)*V)*V*exp (3*T)*B:=hh
      _ = D/(g:ℝ)^(R+1):=by dsimp [D];ring
      _ ≤ _:=div_le_div_of_nonneg_right (by linarith) (by positivity)
  obtain ⟨g₀,hg₀⟩:=eventually_atTop.mp he
  exact ⟨D+1,by positivity,g₀,hg₀⟩

/-- The actual finite coefficient vector identifies its own literal recursive
expectation limits. Only the already proved genuine fixed-n finite remainder
and actual cutoff independence are used. No original expansion or selected
coefficient family is an input. All original n/R/test scopes are unchanged. -/
theorem split_coefficient_eq_limit {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (hw : WeightedEdgeControl A longPart)
    (n R j : ℕ) (f : ℝ→ℝ) (T B : ℝ) (hj : 1≤j) (hjR : j≤R)
    (hf : HuangTest f T B) :
    splitFiniteCoefficient G A n R j f T=actualLimitCoefficients G H j n f := by
  obtain ⟨C,hC,g0,hrem⟩ := split_fixed_remainder G H A hw n R f T B hf
  let fs : HuangTestSpace := ofHuangTest f T B hf
  have hcutoff : actualFunctionCutoff f=testCutoff fs := actualFunctionCutoff_on_space fs
  have hs : ∀ x : ℝ,actualFunctionCutoff f < |x| → f x=0 := by
    rw [hcutoff]
    exact (test_valid fs).2.2.2.2.2
  have hcut (i : ℕ) :
      huangOrbitalExpectation G H (i+3) n f (actualFunctionCutoff f)=
        huangOrbitalExpectation G H (i+3) n f T :=
    orbital_expectation_cutoff_independent G H (i+3) n f _ T hs hf.2.2.2.2.2
  have ha : ∃ C : ℝ,0<C ∧ ∃ G0 : ℕ,∀ i≥G0,0<((i+3:ℕ):ℝ) ∧
      |huangOrbitalExpectation G H (i+3) n f (actualFunctionCutoff f)-
        ∑k∈range (R+1),splitOrbitalSeries G A n R f T k/((i+3:ℕ):ℝ)^k|≤
          C/((i+3:ℕ):ℝ)^(R+1) := by
    refine ⟨C,hC,g0,?_⟩
    intro i hi
    rw [hcut]
    exact hrem (i+3) (by omega)
  have he := inverseLimitCoefficient_eq_of_finite_remainder
    (fun i=>huangOrbitalExpectation G H (i+3) n f (actualFunctionCutoff f))
    (fun i=>((i+3:ℕ):ℝ)) (splitOrbitalSeries G A n R f T) R split_genus_tendsto ha j hjR
  simpa only [splitOrbitalSeries,ite_eq_right (show j≠0 by omega),
    actualLimitCoefficients] using he.symm

/-- The exact source all-E orbital bound, now for the independently defined
actual canonical kappa. The finite coefficient identification is proved from
actual fixed-n tails and finite-order uniqueness; no extraction premise remains. -/
theorem split_orbital_allE {P:PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P)(H:HyperbolicCurveGeometry.{u,v,w} G)(A:HuangCarrierGeometry G H)
    (hw : WeightedEdgeControl A longPart) :
    ∃C:ℕ,8 ≤ C ∧ ∀(g n R:ℕ)(f:ℝ→ℝ)(T B E:ℝ),
      3 ≤ g → HuangTest f T B → ((C*huangOrder R T:ℕ):ℝ)^C*(n+1:ℝ) ≤ g →
      2*R<ambientFactorialIndex g n → T<Real.pi*((g:ℝ)-1+(n:ℝ)/2) → 0 ≤ E →
      (∀h a k:ℕ,1 ≤ k → Stable h (a+k) → carrierComplexity h a k ≤ ⌊2*T/Real.pi⌋₊ →
        ∀x:Fin k→ℝ,(∀i,0 ≤ x i) → complementaryBoundaryTail G g n h a k R x ≤
          E*(1+∑i,x i)^(2*huangOrder R T)*exp (∑i,x i)) →
      (∀x:ℝ,0 ≤ x → orderedSeparatingTail G g n (R+1) x ≤ E*exp x) →
      huangOrbitalRemainder G H (actualLimitCoefficients G H) g n R f T ≤
        (E+(n+1:ℝ)^(R+2)/(g:ℝ)^(R+1)*((C*huangOrder R T:ℕ):ℝ)^(C*huangOrder R T))*
          ((C*huangOrder R T:ℕ):ℝ)^(C*huangOrder R T)*exp (3*T)*B := by
  obtain ⟨C,hC,hmain⟩:=split_finite_orbital G H A hw
  refine ⟨C,hC,?_⟩
  intro g n R f T B E hg hf hdom hN hwhole hE hcarrier hsep
  have hh:=hmain g n R f T B E hg hf hdom hN hwhole hE hcarrier hsep
  have he:∑j∈Icc 1 R,splitFiniteCoefficient G A n R j f T/(g:ℝ)^j =
      ∑j∈Icc 1 R,actualLimitCoefficients G H j n f/(g:ℝ)^j:=by
    apply sum_congr rfl
    intro j hj
    rw [split_coefficient_eq_limit G H A hw n R j f T B (mem_Icc.mp hj).1 (mem_Icc.mp hj).2 hf]
  rw [he] at hh
  exact hh


end WP.V5.Spectral.RecordsProof
