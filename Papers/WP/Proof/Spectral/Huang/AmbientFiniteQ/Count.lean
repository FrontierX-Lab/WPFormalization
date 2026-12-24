import Papers.WP.Proof.Spectral.Huang.AmbientTransfer.Trace
import Papers.WP.Proof.Spectral.Huang.AmbientTransfer.Loss
import Papers.WP.Proof.Spectral.Huang.PositiveDensityTrace.Count

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.AmbientFiniteQ
open WP.External WP.External.HyperbolicPacking WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Spectral WP.V5.AmbientSpectral WP.V5.AmbientTransfer CriticalCountProof CriticalMeanProof DetectorProof
open WP.V5.Spectral.AllGenusCusp PositiveDensityTrace SharpFirstMoment ActualPrefix MeasureTheory Polynomial Real Set Filter Finset
section Generic
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
 {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
 {hc : CompleteAmbient A} (B : SourceBundle A hc) (W : ClassicalWPSource B)
 (S : SpectralGeometry H) (RH : AmbientSpectralRealization A S)

lemma retained_mass_nonneg (g n : ℕ) (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _=>0)) (L : ℝ) (Q j : ℕ) :
    0≤WP.V5.AmbientSpectral.retainedMass A B W RH g n hs X L Q j :=
  integral_nonneg (fun _=>Complex.normSq_nonneg _)

include RH in
lemma exceptionalStatistic_abs_le_count (b : HuangBump) {g n : ℕ}
    (X : G.Moduli g n (fun _=>0)) (ψ : ℝ→ℝ) (t F : ℝ) (ht : t<1/4)
    (hF : 0≤F) (hψ : ∀x:ℝ,|ψ x|≤F)
    (hw : ∀ell:ℝ,0<ell → ell<1/4 → t<ell → ψ (exceptionalMultiplier b ell)=0) :
    |exceptionalStatistic S b X ψ|≤F*(huangPositiveCount S X t:ℝ) := by
  let hs:=RH.finite_below g n X t ht
  rw [WP.V5.AmbientTransfer.exceptionalStatistic_eq_finite_sum A S RH b X ψ t ht hw]
  calc
    _ ≤ ∑j∈hs.toFinset,|exceptionalTerm S b X ψ j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑_j∈hs.toFinset,F := by
      apply sum_le_sum
      intro j _
      cases he:S.positiveEigenvalue X j with
      | none => simpa [exceptionalTerm,he] using hF
      | some ell =>
        by_cases hh:0<ell ∧ ell<1/4
        · simp only [exceptionalTerm,he,ite_eq_left hh]
          exact hψ _
        · simp only [exceptionalTerm,he,ite_eq_right hh,abs_zero]
          exact hF
    _ = _ := by
      simp only [sum_const,nsmul_eq_mul,huangPositiveCount,Nat.card_coe_set_eq,
        Set.ncard_eq_toFinset_card _ hs]
      ring
end Generic

variable {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
 (H:HyperbolicCurveGeometry.{u,v,w} G)(A:AmbientRealization H) {hc:CompleteAmbient A}
 (B:WP.V5.Local.Joint.SourceBundle A hc)(W:ClassicalWPSource B)
 (S:SpectralGeometry H)(RH:AmbientSpectralRealization A S)
lemma actual_removed_trace_zero (b : HuangBump) (L : ℝ) (g n Q : ℕ)
    (hs : WP.Stable g n) (X : G.Moduli g n (fun _=>0)) :
    WP.V5.AmbientSpectral.actualRemovedTrace A B W g n hs X b Q 0 L=0 := by
  have hz:huangPolynomialTest b (0:Polynomial ℝ)=(0:ℝ→ℝ) := by
    funext x
    simp [huangPolynomialTest]
  simp [WP.V5.AmbientSpectral.actualRemovedTrace, WP.V5.AmbientSpectral.actualTrace,
    WP.V5.AmbientSpectral.geometricCutoffTrace, diagonalKernel, radialKernel, hz]

include G H A B W S RH

theorem count_le_twice_retained_trace_all_genus (b : HuangBump) (L t u : ℝ)
    (hL : 1 ≤ L) (_ht : 0 < t) (htu : t < u) (hu : u < 1/4)
    (psi : ℝ → ℝ) (hpsi : ∀ x, 0 ≤ psi x)
    (hone : ∀ ell : ℝ, 0 < ell → ell ≤ t → psi (exceptionalMultiplier b ell)=1)
    (hzero : ∀ ell : ℝ, u < ell → ell < 1/4 → psi (exceptionalMultiplier b ell)=0)
    (g n Q : ℕ) (hn : 3 ≤ n) (hQ : 1 ≤ Q)
    (hdecay : exp (-(2*sqrt (1/4-t)*L)*(Q : ℝ)) ≤ 1/2)
    (X : G.Moduli g n (fun _ => 0)) :
    (huangPositiveCount S X t : ℝ) ≤ 2*WP.V5.AmbientSpectral.smoothRemovedTrace A B W S RH g n
      (by unfold WP.Stable;omega) X b L Q psi := by
  have ht4 : t < 1/4 := htu.trans hu
  let ft := (RH.finite_below g n X t ht4).toFinset
  let fu := (RH.finite_below g n X u hu).toFinset
  have hsub : ft ⊆ fu := by
    intro j hj
    obtain ⟨ell,he,hel⟩ := (Set.Finite.mem_toFinset _).mp hj
    exact (Set.Finite.mem_toFinset _).mpr ⟨ell,he,hel.trans htu.le⟩
  have hsumlo : (huangPositiveCount S X t : ℝ)*(1/2) ≤
      ∑ j∈ft, exceptionalTerm S b X psi j*WP.V5.AmbientSpectral.retainedMass A B W RH g n
        (by unfold WP.Stable;omega) X L Q j := by
    have hc : (∑ _j∈ft, (1/2 : ℝ))=(huangPositiveCount S X t : ℝ)*(1/2) := by
      simp only [sum_const,nsmul_eq_mul,huangPositiveCount,Nat.card_coe_set_eq,
        Set.ncard_eq_toFinset_card _ (RH.finite_below g n X t ht4),ft]
    rw [← hc]
    apply sum_le_sum
    intro j hj
    obtain ⟨ell,he,hel⟩ := (Set.Finite.mem_toFinset _).mp hj
    have hp := S.positive X j ell he
    have hm := WP.V5.AmbientTransfer.enumerated_retained_mass A B W S RH g n (by unfold WP.Stable;omega) (by omega) Q hQ X L (1/4-t) ell hL
      (by linarith) j he (by linarith)
    have hterm : exceptionalTerm S b X psi j=1 := by
      simp only [exceptionalTerm,he,ite_eq_left (show 0 < ell ∧ ell < 1/4 from ⟨hp,hel.trans_lt ht4⟩)]
      exact hone ell hp hel
    rw [hterm,one_mul]
    linarith [hm.2.2]
  have hsum : (∑ j∈ft, exceptionalTerm S b X psi j*WP.V5.AmbientSpectral.retainedMass A B W RH g n
      (by unfold WP.Stable;omega) X L Q j) ≤
      ∑ j∈fu, exceptionalTerm S b X psi j*WP.V5.AmbientSpectral.retainedMass A B W RH g n
        (by unfold WP.Stable;omega) X L Q j := by
    apply sum_le_sum_of_subset_of_nonneg hsub
    intro j _hj _hjt
    exact mul_nonneg (exceptionalTerm_nonneg S b X psi hpsi j)
      (retained_mass_nonneg A B W S RH g n _ X L Q j)
  rw [WP.V5.AmbientTransfer.smoothRemovedTrace_eq_finite_sum A B W S RH g n _ X b L Q psi u hu (fun ell _hp hell hule => hzero ell hule hell)]
  linarith

theorem exists_actual_count_trace_cutoff_all_genus (b : HuangBump) (L testBound:ℝ)(hL:1 ≤ L)(hTestBound:0 ≤ testBound)
    (hTest:∀j:ℕ,1 ≤ j→HuangTest (huangConvolutionTest b j) ((j:ℝ)*L) testBound)
    (t : ℝ) (ht : 0 < t) (ht4 : t < 1/4) :
    ∃ Q0 : ℕ, 1 ≤ Q0 ∧ ∀ (g n : ℕ) (_hn : 3 ≤ n),
      ∀ X : G.Moduli g n (fun _ => 0),
        (huangPositiveCount S X t : ℝ) ≤
          2*WP.V5.AmbientSpectral.actualTrace A B W g n (by unfold WP.Stable;omega) X b Q0 1 L := by
  obtain ⟨psi,u,htu,hu,hpsi,hbounds,hone,hzero⟩ := exists_prefix_smooth_test b t ht ht4
  obtain ⟨Q0,hQ0,hdecay⟩ := exists_retained_prefix_degree L t hL ht ht4
  refine ⟨Q0,hQ0,?_⟩
  intro g n hn X
  have hcomp := (WP.V5.AmbientSpectral.Classical.smooth_compression G H A B W S RH b
    L testBound hL hTestBound hTest (testQuotient psi)
    (testQuotient_exceptional psi hpsi) g n Q0 (by unfold WP.Stable;omega) hn hQ0 X).2 0 1 zero_le_one
      (fun x _hx => by simpa only [Polynomial.eval_zero,zero_sub,abs_neg] using quotient_unit_bound psi hpsi hbounds x)
  rw [actual_removed_trace_zero G H A B W b L g n Q0 _ X,
    sub_zero,one_mul,testQuotient_cancel psi hpsi] at hcomp
  have hlo := count_le_twice_retained_trace_all_genus G H A B W S RH b L t u hL ht htu hu
    psi (fun x => (hbounds x).1) (fun ell hp hel => hone ell hp.le hel) hzero
    g n Q0 hn hQ0 (hdecay Q0 le_rfl) X
  exact hlo.trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hcomp) (by norm_num))

theorem actual_local_count_all_genus (b : HuangBump) (L testBound:ℝ)(hL:1 ≤ L)(hTestBound:0 ≤ testBound)
    (hTest:∀j:ℕ,1 ≤ j→HuangTest (huangConvolutionTest b j) ((j:ℝ)*L) testBound)
    (M t : ℝ) (hM : 0 ≤ M) (ht : 0 < t) (ht4 : t < 1/4) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (g n : ℕ) (_hn : 3 ≤ n),
      g ≤ n →
      Integrable (fun X:G.Moduli g n (fun _=>0)=>huangPrimitiveOrbital H X (huangConvolutionTest b 1) L) (wpProbability G g n) →
      (∫ X : G.Moduli g n (fun _ => 0),
        |huangPrimitiveOrbital H X (huangConvolutionTest b 1) L| ∂wpProbability G g n) ≤ M*(n : ℝ) →
      Integrable (fun X : G.Moduli g n (fun _ => 0) => (huangPositiveCount S X t : ℝ)) (wpProbability G g n) ∧
        huangExpectedPositiveCount G S g n t ≤ C*(n : ℝ) := by
  obtain ⟨C0,hC0,htrace⟩ := actual_trace_linear_Q_all_genus G H A B W b L testBound hL hTestBound hTest M hM
  obtain ⟨Q0,hQ0,hpoint⟩ := exists_actual_count_trace_cutoff_all_genus G H A B W S RH b L testBound hL hTestBound hTest t ht ht4
  let C : ℝ := 2*C0*(1+(Q0 : ℝ))
  refine ⟨C,by dsimp [C];nlinarith [Nat.cast_nonneg (α := ℝ) Q0],?_⟩
  intro g n hn hgn hIntBase horb
  obtain ⟨hi,hbound⟩ := htrace g n Q0 hn hQ0 hgn hIntBase horb
  have hp := hpoint g n hn
  have hmeas : AEStronglyMeasurable (fun X : G.Moduli g n (fun _ => 0) =>
      (huangPositiveCount S X t : ℝ)) (wpProbability G g n) := ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp
    (measurable_positiveCount S g n t)).aestronglyMeasurable
  have hcount : Integrable (fun X : G.Moduli g n (fun _ => 0) => (huangPositiveCount S X t : ℝ))
      (wpProbability G g n) := by
    apply (hi.const_mul 2).mono' hmeas
    exact ae_of_all _ (fun X => by
      rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
      exact hp X)
  refine ⟨hcount,?_⟩
  have hmean := integral_mono hcount (hi.const_mul 2) hp
  change (∫ X, (huangPositiveCount S X t : ℝ) ∂wpProbability G g n) ≤ _
  calc
    _ ≤ 2*(∫ X,WP.V5.AmbientSpectral.actualTrace A B W g n (by unfold WP.Stable;omega) X b Q0 1 L ∂wpProbability G g n) := by
      simpa only [integral_const_mul] using hmean
    _ ≤ 2*(C0*(n : ℝ)*(1+(Q0 : ℝ))) := mul_le_mul_of_nonneg_left hbound (by norm_num)
    _ = C*(n : ℝ) := by dsimp [C];ring

end WP.V5.AmbientFiniteQ
