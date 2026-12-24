import Papers.WP.Proof.Spectral.Huang.IntegratedCarrierSplit
import Papers.WP.Proof.Spectral.Huang.Simple.OrbitalFiniteCoefficientError

/-! Only the long part of the statistic needs edge estimates. -/
noncomputable section
universe u v w
namespace WP.V5.Spectral.RecordsProof
open WP WP.External RetainedProof RawFollowup MeasureTheory Finset Real

theorem simple_integrable_at_genus (P:PsiTheory)(G:WeilPeterssonGeometry.{u,v} P) :
    ∃C:ℕ,8 ≤ C ∧ ∀(g n R:ℕ)(f:ℝ→ℝ)(T B E:ℝ),
      3 ≤ g → HuangTest f T B → 0 ≤ E →
      ((C*(R+1):ℕ):ℝ)^C*(n+1:ℝ) ≤ g → 2*R<ambientFactorialIndex g n →
      (∀y:ℝ,0 ≤ y → orderedSeparatingTail G g n (R+1) y ≤ E*exp y) →
      IntegrableOn (repetitionSeries f (simpleVolumeKernel G g n)) (Set.Ioi 0) volume := by
  obtain ⟨C,hC,hkernel⟩:=actual_simple_kernel_allE P G
  refine ⟨C,hC,?_⟩
  intro g n R f T B E hg hf hE hdom hN htail
  let M:ℝ:=E+(n+1:ℝ)^(R+2)/(g:ℝ)^(R+1)*((C*(R+1):ℕ):ℝ)^(C*(R+1))
  have hM:0 ≤ M:=by dsimp [M];positivity
  have hbound:∀x:ℝ,0<x → |simpleKernelError G g n R x| ≤ M*(1+x)^(2*R+2)*exp x:=
    fun x hx=>hkernel g n R x E hx.le hE hdom hN htail
  obtain ⟨herror,_⟩:=repetition_integrability_of_physical f T B hf (simpleKernelError G g n R)
    (simple_kernel_error_measurable G g n R hg) M (2*R+2) hM hbound
  have hlead:=actual_leading_repetition_integrable f T B hf
  have hcoeff:∀j∈Finset.Icc 1 R,IntegrableOn (repetitionSeries f (simpleVolumeCoefficient G n R j)) (Set.Ioi 0) volume:=
    fun j hj=>actual_simple_coefficient_integrable P G n R j (Finset.mem_Icc.mp hj).1 f T B hf
  have hi:=repetition_prefix_integral_identity f T hf.2.2.2.2.2
    (simpleVolumeKernel G g n) simpleLeadingKernel (simpleVolumeCoefficient G n R) (Icc 1 R) (g:ℝ)
    hlead hcoeff herror
  exact hi.1

/-- At the additive expansion threshold both parts are integrable before
the two simple orbital integrals are combined. -/
theorem simple_integral_split {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P) :
    ∃ c : ℕ, 8 ≤ c ∧ ∀ (g n R : ℕ) (f : ℝ → ℝ) (T B E : ℝ),
      3 ≤ g → HuangTest f T B → 0 ≤ E →
      ((c * huangOrder R T : ℕ) : ℝ)^c * (n + 1 : ℝ) ≤ g →
      2 * R < ambientFactorialIndex g n →
      (∀ y : ℝ, 0 ≤ y → orderedSeparatingTail G g n (R+1) y ≤ E * exp y) →
      huangSimpleIntegral G g n (shortPart f) + huangSimpleIntegral G g n (longPart f) =
        huangSimpleIntegral G g n f := by
  obtain ⟨c, hc, hi⟩ := simple_integrable_at_genus P G
  refine ⟨c, hc, ?_⟩
  intro g n R f T B E hg hf hE hdom hN ht
  have hd : ((c * (R + 1) : ℕ) : ℝ)^c * (n + 1 : ℝ) ≤ g :=
    le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.cast_le.mpr (Nat.mul_le_mul_left c (huang_order_ge R T))) _) (by positivity)) hdom
  have hs := shortPart_test hf
  have hl := longPart_test hf
  have h₁ := hi g n R _ 1 B E hg hs hE hd hN ht
  have h₂ := hi g n R _ T B E hg hl hE hd hN ht
  let W := simpleVolumeKernel G g n
  change (∫ x in Set.Ioi (0 : ℝ), repetitionSeries (shortPart f) W x) +
    (∫ x in Set.Ioi (0 : ℝ), repetitionSeries (longPart f) W x) =
    ∫ x in Set.Ioi (0 : ℝ), repetitionSeries f W x
  rw [← integral_add h₁ h₂]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  change 0 < x at hx
  change repetitionSeries (shortPart f) W x + repetitionSeries (longPart f) W x = repetitionSeries f W x
  unfold repetitionSeries
  rw [← (repetition_summable _ 1 hs.2.2.2.2.2 W x hx).tsum_add
    (repetition_summable _ T hl.2.2.2.2.2 W x hx)]
  apply tsum_congr
  intro j
  unfold repetitionTerm shortPart longPart
  split <;> ring

/-- Literal sum of the actual simple repetition coefficient and nonsimple
finite-record coefficient integrals. Its remaining R/T dependence is explicit. -/
def splitFiniteCoefficient {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    {H:HyperbolicCurveGeometry.{u,v,w} G}(A:HuangCarrierGeometry G H)
    (n R j:ℕ)(f:ℝ→ℝ)(T:ℝ) : ℝ :=
  actualSimpleCoefficient G n R j f+actualNonsimpleCoefficient G A n R j (longPart f) T

/-- Full actual all-E orbital error with literal finite coefficient integrals.
All kernel, fibre, repetition, pattern/type, cutoff and expectation assembly is
proved here. Identification with the canonical kappa remains a separate task. -/
theorem split_finite_orbital {P:PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P)(H:HyperbolicCurveGeometry.{u,v,w} G)(A:HuangCarrierGeometry G H)
    (hw : WeightedEdgeControl A longPart) :
    ∃C:ℕ,8 ≤ C ∧ ∀(g n R:ℕ)(f:ℝ→ℝ)(T B E:ℝ),
      3 ≤ g → HuangTest f T B → ((C*huangOrder R T:ℕ):ℝ)^C*(n+1:ℝ) ≤ g →
      2*R<ambientFactorialIndex g n → T<Real.pi*((g:ℝ)-1+(n:ℝ)/2) → 0 ≤ E →
      (∀h a k:ℕ,1 ≤ k → Stable h (a+k) → carrierComplexity h a k ≤ ⌊2*T/Real.pi⌋₊ →
        ∀x:Fin k→ℝ,(∀i,0 ≤ x i) → complementaryBoundaryTail G g n h a k R x ≤
          E*(1+∑i,x i)^(2*huangOrder R T)*exp (∑i,x i)) →
      (∀x:ℝ,0 ≤ x → orderedSeparatingTail G g n (R+1) x ≤ E*exp x) →
      |huangOrbitalExpectation G H g n f T-huangLeadingOrbital f-
        ∑j∈Icc 1 R,splitFiniteCoefficient G A n R j f T/(g:ℝ)^j| ≤
        (E+(n+1:ℝ)^(R+2)/(g:ℝ)^(R+1)*((C*huangOrder R T:ℕ):ℝ)^(C*huangOrder R T))*
          ((C*huangOrder R T:ℕ):ℝ)^(C*huangOrder R T)*exp (3*T)*B := by
  obtain ⟨s,hs,hsimple⟩:=actual_simple_orbital_uniform P G
  obtain ⟨nC,hnC,hnonsimple⟩:=actual_nonsimple_orbital_expansion_with_weight G H A longPart hw
  obtain ⟨r, hr, hsplit⟩ := simple_integral_split G
  let D:=max (max s nC) r
  let C:=D+4
  have hD:8 ≤ D:=hs.trans (le_trans (le_max_left _ _) (le_max_left _ _))
  have hC:8 ≤ C:=by dsimp [C];omega
  have hsD:s ≤ D:=le_trans (le_max_left _ _) (le_max_left _ _)
  have hnD:nC ≤ D:=le_trans (le_max_right _ _) (le_max_left _ _)
  have hDC:D ≤ C:=by dsimp [C];omega
  have hDC1:D+1 ≤ C:=by dsimp [C];omega
  refine ⟨C,hC,?_⟩
  intro g n R f T B E hg hf hdom hN hwhole hE hcarrier hsep
  let ρ:=huangOrder R T
  let S:ℝ:=(n+1:ℝ)^(R+2)/(g:ℝ)^(R+1)
  let V:ℝ:=((D*ρ:ℕ):ℝ)^(D*ρ)
  let W:ℝ:=((C*ρ:ℕ):ℝ)^(C*ρ)
  let M:ℝ:=E+S*V
  let M':ℝ:=E+S*W
  have hρ:1 ≤ ρ:=huang_order_pos R T
  have hS:0 ≤ S:=by dsimp [S];positivity
  have hV:0 ≤ V:=by dsimp [V];positivity
  have hM:0 ≤ M:=by dsimp [M];positivity
  have hM':0 ≤ M':=by dsimp [M',W];positivity
  have hsdom:=weaker_domain_mono s C R n g T (by omega) (hsD.trans hDC) hdom
  have hndom:=weaker_domain_mono nC C R n g T (by omega) (hnD.trans hDC) hdom
  have hsimple':=hsimple g n R f T B E hg hf hE hsdom hN hsep
  have hrdom := weaker_domain_mono r C R n g T (by omega)
    ((show r ≤ D from le_max_right _ _).trans hDC) hdom
  have hsum := integrated_carrier_split G H A hg hf hwhole
  rw [hsplit g n R f T B E hg hf hE hrdom hN hsep, ← sub_eq_iff_eq_add'] at hsum
  have hnonsimple' := hnonsimple g n R f T B E hf hndom hN hE hcarrier
  rw [← hsum] at hnonsimple'
  have hps:((s*ρ:ℕ):ℝ)^(s*ρ) ≤ V:=full_cost_power_mono s D ρ (by omega) hρ hsD
  have hpn:((nC*ρ:ℕ):ℝ)^(nC*ρ) ≤ V:=full_cost_power_mono nC D ρ (by omega) hρ hnD
  have hbound (c:ℕ)(hc:0 ≤ ((c*ρ:ℕ):ℝ)^(c*ρ))(hp:((c*ρ:ℕ):ℝ)^(c*ρ) ≤ V) :
      (E+S*((c*ρ:ℕ):ℝ)^(c*ρ))*((c*ρ:ℕ):ℝ)^(c*ρ)*exp (3*T)*B ≤ M*V*exp (3*T)*B:=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_left hp hS)) hp hc hM) (exp_pos _).le) hf.2.1
  have hse:=hsimple'.trans (hbound s (by positivity) hps)
  have hne:=hnonsimple'.trans (hbound nC (by positivity) hpn)
  have he:huangOrbitalExpectation G H g n f T-huangLeadingOrbital f-
      ∑j∈Icc 1 R,splitFiniteCoefficient G A n R j f T/(g:ℝ)^j =
      (huangSimpleIntegral G g n f-huangLeadingOrbital f-∑j∈Icc 1 R,actualSimpleCoefficient G n R j f/(g:ℝ)^j)+
      (huangOrbitalExpectation G H g n f T-huangSimpleIntegral G g n f-
        ∑j∈Icc 1 R,actualNonsimpleCoefficient G A n R j (longPart f) T/(g:ℝ)^j):=by
    unfold splitFiniteCoefficient
    simp_rw [add_div]
    rw [sum_add_distrib]
    ring
  have hVV:2*V ≤ W:=two_cost_power_mono D C ρ (by omega) hDC1 hρ
  have hMW:M ≤ M':=add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (full_cost_power_mono D C ρ (by omega) hρ hDC) hS)
  rw [he]
  calc
    _ ≤ |huangSimpleIntegral G g n f-huangLeadingOrbital f-∑j∈Icc 1 R,actualSimpleCoefficient G n R j f/(g:ℝ)^j|+
      |huangOrbitalExpectation G H g n f T-huangSimpleIntegral G g n f-
        ∑j∈Icc 1 R,actualNonsimpleCoefficient G A n R j (longPart f) T/(g:ℝ)^j|:=abs_add_le _ _
    _ ≤ M*V*exp (3*T)*B+M*V*exp (3*T)*B:=add_le_add hse hne
    _ = M*(2*V)*exp (3*T)*B:=by ring
    _ ≤ M'*W*exp (3*T)*B:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul hMW hVV (by positivity) hM') (exp_pos _).le) hf.2.1
    _ = _:=by rfl

end WP.V5.Spectral.RecordsProof
