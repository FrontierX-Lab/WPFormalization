import Papers.WP.Proof.Spectral.Huang.PositiveDensityBudgets.UniformTrace
import Papers.WP.Proof.Spectral.Huang.AmbientFullMultiplicity.Measure
import Papers.WP.Proof.Spectral.Huang.LowEnergyTailTransfer.Counter

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
namespace WP.V5.Spectral.PositiveBudgets
open WP WP.External WP.V5.Spectral WP.V5.AmbientSpectral
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open CriticalCountProof CriticalMeanProof DetectorProof AmbientPositive SharpFirstMoment FullMultiplicity
open MeasureTheory Set Filter
open scoped _root_.Topology ENNReal

/-- The literal actual closed positive prefix is the full finite repeated
catalogue count; no toReal operation hides infinity. -/
lemma actual_prefix_eq_count
 {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}{H:HyperbolicCurveGeometry.{u,v,w} G}
 (A:AmbientRealization H){hc:CompleteAmbient A}(B:SourceBundle A hc)(W:ClassicalWPSource B)
 (S:SpectralGeometry H)(RH:AmbientSpectralRealization A S)(hGraph:SourceGraphCertificates W)
 (g n:ℕ)(hs:WP.Stable g n)(X:G.Moduli g n (fun _=>0))(t:ℝ)(ht:t<1/4):
 ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group (hGraph g n hs X) {e|e.val≤t}=
   (huangPositiveCount S X t:ENNReal):=by
 classical
 rw [WP.V5.AmbientMultiplicity.actual_lowEnergyMeasure_eq_source S A RH B W hGraph,
   LowEnergyTailTransfer.source_prefix_as_nat_tsum S X t ht]
 let F:Finset ℕ:=(RH.finite_below g n X t ht).toFinset
 rw [tsum_eq_sum (s:=F) (fun j hj=>by
   have hn:¬∃ell:ℝ,S.positiveEigenvalue X j=some ell ∧ell≤t:=by
     intro h
     exact hj ((Set.Finite.mem_toFinset _).mpr h)
   simp only [ite_eq_right hn])]
 have he:∀j∈F,(if (∃ell:ℝ,S.positiveEigenvalue X j=some ell ∧ell≤t) then (1:ENNReal) else 0)=1:=by
   intro j hj
   exact ite_eq_left ((Set.Finite.mem_toFinset _).mp hj)
 simp_rw [Finset.sum_congr rfl he]
 simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
 simp only [huangPositiveCount,Nat.card_coe_set_eq,Set.ncard_eq_toFinset_card _ (RH.finite_below g n X t ht),F]

/-- The exact positive prefix contains rank `j+1` precisely when that
original catalogue entry exists and lies in the closed prefix. -/
theorem source_positive_count_has_rank_iff {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} (S : SpectralGeometry H)
    {g n : ℕ} (X : G.Moduli g n (fun _ => 0)) (j : ℕ) (t : ℝ)
    (hFinite : {i : ℕ | ∃ ell : ℝ, S.positiveEigenvalue X i = some ell ∧ ell ≤ t}.Finite) :
    j < huangPositiveCount S X t ↔
      ∃ ell : ℝ, S.positiveEigenvalue X (j+1) = some ell ∧ ell ≤ t := by
  classical
  let C := hFinite.toFinset
  have hCard : huangPositiveCount S X t = C.card := by
    simp only [huangPositiveCount,Nat.card_coe_set_eq,Set.ncard_eq_toFinset_card _ hFinite,C]
  have hEarlier (k i : ℕ) (hi : 1 ≤ i) (hik : i ≤ k) (hk : k ∈ C) : i ∈ C := by
    obtain ⟨ell,he,hlt⟩ := (Set.Finite.mem_toFinset _).mp hk
    obtain ⟨a,ha⟩ := S.initial_segment X i k ell hi hik he
    exact (Set.Finite.mem_toFinset _).mpr ⟨a,ha,(S.ordered X i k a ell hi hik ha he).trans hlt⟩
  have hPos (k : ℕ) (hk : k ∈ C) : 1 ≤ k := by
    by_contra! h
    have hz : k = 0 := by omega
    obtain ⟨ell,he,_⟩ := (Set.Finite.mem_toFinset _).mp hk
    rw [hz,S.index_zero X] at he
    contradiction
  rw [hCard]
  change j < C.card ↔ j+1 ∈ {k | ∃ ell, S.positiveEigenvalue X k = some ell ∧ ell ≤ t}
  rw [←Set.Finite.mem_toFinset hFinite]
  constructor
  · intro h
    by_contra hk
    have hSub : C ⊆ Finset.Icc 1 j := by
      intro k hmem
      refine Finset.mem_Icc.mpr ⟨hPos k hmem,?_⟩
      by_contra! hgt
      exact hk (hEarlier k (j+1) (by omega) (by omega) hmem)
    have hle := Finset.card_le_card hSub
    rw [Nat.card_Icc] at hle
    omega
  · intro h
    have hSub : Finset.Icc 1 (j+1) ⊆ C := by
      intro k hk
      exact hEarlier (j+1) k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2 h
    have hle := Finset.card_le_card hSub
    rw [Nat.card_Icc] at hle
    omega

lemma count_nonpositive
 {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}{H:HyperbolicCurveGeometry.{u,v,w} G}
 (S:SpectralGeometry H){g n:ℕ}(X:G.Moduli g n (fun _=>0))(t:ℝ)(ht:t≤0):
 huangPositiveCount S X t=0:=by
 have he:{j:ℕ|∃ell:ℝ,S.positiveEigenvalue X j=some ell ∧ell≤t}=∅:=by
   apply Set.eq_empty_iff_forall_notMem.mpr
   rintro j ⟨ell,he,hle⟩
   have hp:=S.positive X j ell he
   linarith
 simpa only [huangPositiveCount,he] using (Nat.card_of_isEmpty (α:=↥(∅:Set ℕ)))

/-- Paper eq:positive-local-count on each fixed positive density interval.
The original actual full residual+cuspidal closed prefix is Borel and truly
integrable. ALL real t<quarter are covered; t<=0 is the genuine zero case. -/
theorem uniform_actual_positive_local_count
 {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}{H:HyperbolicCurveGeometry.{u,v,w} G}
 (Top:MulticurveTopology.{u,v,w,z} G H)(MI:MirzakhaniIntegration G H Top)
 (A:AmbientRealization H)(AC:AmbientCurveCompatibility A Top)
 (B:SourceBundle A AC.complete_domain)(W:ClassicalWPSource B)
 (M:HuangBorderedModuliFamily.{u,v,w} G)(D:ClassicalBorderedWPSource W M)
 (S:SpectralGeometry H)(RH:AmbientSpectralRealization A S)(hGraph:SourceGraphCertificates W)
 (b:HuangBump)(L testBound:ℝ)(hL:1≤L)(hTestBound:0≤testBound)
 (hTest:∀j:ℕ,1≤j→HuangTest (huangConvolutionTest b j) ((j:ℝ)*L) testBound)
 (a U:ℝ)(ha:0<a)(hU:0≤U)(t:ℝ)(ht:t<1/4):
 ∃C:ℝ,1≤C ∧∃N:ℕ,3≤N ∧∀g:ℕ,N≤g→∀n:ℕ,
 a*(g:ℝ)≤(n:ℝ)→(n:ℝ)≤U*(g:ℝ)→∀hs:WP.Stable g n,
 Measurable (fun X:G.Moduli g n (fun _=>0)=>
   ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group (hGraph g n hs X) {e|e.val≤t}) ∧
 Integrable (fun X:G.Moduli g n (fun _=>0)=>
   (ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group (hGraph g n hs X) {e|e.val≤t}).toReal)
   (wpProbability G g n) ∧
 (∫X:G.Moduli g n (fun _=>0),
   (ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group (hGraph g n hs X) {e|e.val≤t}).toReal
   ∂wpProbability G g n)≤C*(g:ℝ):=by
 by_cases htp:0<t
 · obtain ⟨M0,hM0,N,hN,hBase⟩:=uniform_base_moment Top MI A AC B W M D b L testBound hTest a U ha hU
   obtain ⟨C,hC,hCount⟩:=positive_local_count G H A B W S RH b L testBound hL hTestBound hTest U M0 t hU hM0 htp ht
   refine ⟨C,hC,N,hN,?_⟩
   intro g hg n hna hnu hs
   have hB:=hBase g hg n hna hnu
   have hh:=hCount g n (hN.trans hg) hB.1 hnu hB.2.1 hB.2.2
   have he:∀X:G.Moduli g n (fun _=>0),
     ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group (hGraph g n hs X) {e|e.val≤t}=
       (huangPositiveCount S X t:ENNReal):=fun X=>actual_prefix_eq_count A B W S RH hGraph g n hs X t ht
   constructor
   · simpa only [he,Function.comp_def] using (measurable_of_countable (fun k:ℕ=>(k:ENNReal))).comp
       (measurable_positiveCount S g n t)
   · simpa only [he,ENNReal.toReal_natCast,huangExpectedPositiveCount] using hh
 · refine ⟨1,le_rfl,3,le_rfl,?_⟩
   intro g hg n hna hnu hs
   have he:∀X:G.Moduli g n (fun _=>0),
     ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group (hGraph g n hs X) {e|e.val≤t}=0:=by
     intro X
     rw [actual_prefix_eq_count A B W S RH hGraph g n hs X t ht,count_nonpositive S X t (le_of_not_gt htp)]
     simp only [Nat.cast_zero]
   simp only [he,ENNReal.toReal_zero,integral_zero,one_mul]
   exact ⟨measurable_const,integrable_zero _ _ _,Nat.cast_nonneg _⟩

/-- Literal compact-K original local expected-count statement, with the
SAME actual operator measure and no hidden optional-spectrum premise. -/
theorem compact_actual_positive_local_count
 {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}{H:HyperbolicCurveGeometry.{u,v,w} G}
 (Top:MulticurveTopology.{u,v,w,z} G H)(MI:MirzakhaniIntegration G H Top)
 (A:AmbientRealization H)(AC:AmbientCurveCompatibility A Top)
 (B:SourceBundle A AC.complete_domain)(W:ClassicalWPSource B)
 (M:HuangBorderedModuliFamily.{u,v,w} G)(D:ClassicalBorderedWPSource W M)
 (S:SpectralGeometry H)(RH:AmbientSpectralRealization A S)(hGraph:SourceGraphCertificates W)
 (b:HuangBump)(L testBound:ℝ)(hL:1≤L)(hTestBound:0≤testBound)
 (hTest:∀j:ℕ,1≤j→HuangTest (huangConvolutionTest b j) ((j:ℝ)*L) testBound)
 (K:Set ℝ)(hK:IsCompact K)(hpos:K⊆Ioi (0:ℝ))(t:ℝ)(ht:t<1/4):
 ∃C:ℝ,1≤C ∧∃N:ℕ,3≤N ∧∀g:ℕ,N≤g→∀n:ℕ,(n:ℝ)/(g:ℝ)∈K→∀hs:WP.Stable g n,
 Measurable (fun X:G.Moduli g n (fun _=>0)=>
   ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group (hGraph g n hs X) {e|e.val≤t}) ∧
 Integrable (fun X:G.Moduli g n (fun _=>0)=>
   (ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group (hGraph g n hs X) {e|e.val≤t}).toReal)
   (wpProbability G g n) ∧
 (∫X:G.Moduli g n (fun _=>0),
   (ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group (hGraph g n hs X) {e|e.val≤t}).toReal
   ∂wpProbability G g n)≤C*(g:ℝ):=by
 obtain ⟨a,U,ha,hU,hbox⟩:=compact_positive_bounds K hK hpos
 obtain ⟨C,hC,N,hN,hCount⟩:=uniform_actual_positive_local_count Top MI A AC B W M D S RH hGraph
   b L testBound hL hTestBound hTest a U ha hU t ht
 refine ⟨C,hC,N,hN,?_⟩
 intro g hg n hnk hs
 have hgp:0<(g:ℝ):=by exact_mod_cast (show 0<g by have hh:=hN.trans hg;omega)
 have hb:=hbox _ hnk
 exact hCount g hg n ((le_div_iff₀ hgp).mp hb.1) ((div_le_iff₀ hgp).mp hb.2) hs
end WP.V5.Spectral.PositiveBudgets
