import Papers.WP.Proof.Spectral.Huang.AmbientFiniteQ.FiniteQ
import Papers.WP.Proof.Spectral.Huang.AllGenusOrbitalMean.Moment
import Papers.WP.Proof.Spectral.Huang.AllGenusCuspCompletion.Orbital
import Papers.WP.Proof.Spectral.Huang.PositiveDensityLimit.ApproximationLimit

/-! The original (V.9) joint limit: the surface parameters vary jointly,
while the polynomial degree and its approximation error are held fixed. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter MeasureTheory Set
open scoped Topology
universe u v w z

namespace WP.V5.AmbientFiniteQ

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.AmbientSpectral WP.V5.Stage1.OrbitalEndpoint
open CriticalCountProof CriticalMeanProof DetectorProof PositiveDensityLimit

/-- The joint parameter limit used in (V.9). The genus coordinate may
stay bounded or oscillate, including along the entire genus-zero family. -/
def cuspDominatedWPFilter : Filter (ℕ × ℕ) :=
  comap Prod.snd atTop ⊓ comap (fun gn : ℕ × ℕ => (gn.1 : ℝ) / (gn.2 : ℝ)) (𝓝 0)

private theorem tendsto_cuspDominatedWPFilter {s : ℕ → ℕ × ℕ} :
    Tendsto s atTop cuspDominatedWPFilter ↔
      Tendsto (fun i => (s i).2) atTop atTop ∧
      Tendsto (fun i => ((s i).1 : ℝ) / ((s i).2 : ℝ)) atTop (𝓝 0) := by
  simp only [cuspDominatedWPFilter, tendsto_inf, tendsto_comap_iff, Function.comp_def]

private instance : cuspDominatedWPFilter.NeBot := by
  have h0 : Tendsto (fun i : ℕ => ((0 : ℕ), i)) atTop cuspDominatedWPFilter :=
    tendsto_cuspDominatedWPFilter.mpr
      ⟨tendsto_id, by simpa only [Nat.cast_zero, zero_div] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))⟩
  exact h0.neBot

private instance : cuspDominatedWPFilter.IsCountablyGenerated := by
  unfold cuspDominatedWPFilter
  infer_instance

private theorem eventually_cuspDominatedWPFilter {p : ℕ × ℕ → Prop}
    (h : ∀ (g n : ℕ → ℕ), Tendsto n atTop atTop →
      Tendsto (fun i => (g i : ℝ)/(n i : ℝ)) atTop (𝓝 0) →
      ∀ᶠ i in atTop, p (g i, n i)) :
    ∀ᶠ gn in cuspDominatedWPFilter, p gn := by
  classical
  let F := cuspDominatedWPFilter
  let f (gn : ℕ × ℕ) : ℝ := if p gn then 0 else 1
  have hf : Tendsto f F (𝓝 0) := by
    apply tendsto_of_seq_tendsto
    intro s hs
    have hs := tendsto_cuspDominatedWPFilter.mp hs
    apply (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)).congr'
    filter_upwards [h (fun i => (s i).1) (fun i => (s i).2) hs.1 hs.2] with i hi
    simp [f, hi]
  filter_upwards [(tendsto_order.mp hf).2 1 zero_lt_one] with gn hgn
  by_contra hbad
  simp [f, hbad] at hgn

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) {hc : CompleteAmbient A}
    (B : SourceBundle A hc) (W : ClassicalWPSource B)
    (Slices : ClassicalBorderedSlices W) (M : HuangBorderedModuliFamily.{u,v,w} G)
    (N : NativeBorderedFamilySource Slices M)
    (Top : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H Top)
    (AC : AmbientCurveCompatibility A Top)
    (S : SpectralGeometry H) (RH : AmbientSpectralRealization A S)

include A B W Slices N Top MI AC RH in
/-- The physical WP expectation in (V.9), centered at the original
critical orbital functional and including all positive spectral multiplicities.
The constants work on the joint parameter filter, before the choice
of degree, approximating polynomial, or approximation error. -/
theorem actual_cusp_spectral_transfer_limsup
    (b : HuangBump) (ψ : ℝ → ℝ) (hψ : ExceptionalTest ψ) :
    ∃ L C c : ℝ, 1 ≤ L ∧ 1 ≤ C ∧ 0 < c ∧
      ∀ (Q : ℕ), 1 ≤ Q → ∀ (p : Polynomial ℝ) (e : ℝ),
        0 ≤ e → (Polynomial.X*p).natDegree ≤ Q →
        (∀ x ∈ Icc 0 (huangMultiplierA b), |p.eval x - testQuotient ψ x| ≤ e) →
        limsup (fun gn : ℕ × ℕ =>
          ∫ X : G.Moduli gn.1 gn.2 (fun _ => 0),
            |exceptionalStatistic S b X ψ / (gn.2 : ℝ) -
              criticalOrbitalFunctional M
                (huangPolynomialTest b (Polynomial.X*p)) ((Q : ℝ)*L)|
              ∂wpProbability G gn.1 gn.2) cuspDominatedWPFilter ≤
          C*((1+(Q : ℝ)^2)*e + Real.exp (-c*(Q : ℝ))) := by
  obtain ⟨L,testBound,hL,hTestBound,_ha,hTest⟩ := actual_bump_tests b
  let f := huangConvolutionTest b 1
  let K := |criticalOrbitalFunctional M (fun t => |f t|) L|+1
  have hf : HuangTest f L testBound := by
    simpa only [f, Nat.cast_one, one_mul] using hTest 1 le_rfl
  obtain ⟨C,c,hC,hc',hfinite⟩ :=
    actual_finite_Q_all_genus G H A B W S RH b L testBound hL hTestBound hTest
      (testQuotient ψ) (testQuotient_exceptional ψ hψ) K (by dsimp only [K]; positivity)
  have hbase : ∀ᶠ gn in cuspDominatedWPFilter,
      Integrable (fun X : G.Moduli gn.1 gn.2 (fun _ => 0) =>
        huangPrimitiveOrbital H X f L) (wpProbability G gn.1 gn.2) ∧
      (∫ X : G.Moduli gn.1 gn.2 (fun _ => 0),
        |huangPrimitiveOrbital H X f L| ∂wpProbability G gn.1 gn.2) ≤ K*(gn.2 : ℝ) := by
    apply eventually_cuspDominatedWPFilter
    intro g n hn hr
    exact WP.V5.AllGenusOrbital.original_full_orbital_cusp_absolute_moment_fixed_bound
      H Top MI A AC B W Slices M N g n hn hr f L testBound hf
  have hvalid : ∀ᶠ gn in cuspDominatedWPFilter, 3 ≤ gn.2 ∧ gn.1 ≤ gn.2 := by
    apply eventually_cuspDominatedWPFilter
    intro g n hn hr
    filter_upwards [hn.eventually_ge_atTop 3, (tendsto_order.mp hr).2 1 zero_lt_one] with i hni hgi
    have hnp : 0 < (n i : ℝ) := by exact_mod_cast (show 0 < n i by omega)
    exact ⟨hni, by exact_mod_cast (div_le_one hnp).mp hgi.le⟩
  have hrem : Tendsto (fun gn : ℕ × ℕ => C / (gn.2 : ℝ))
      cuspDominatedWPFilter (𝓝 0) := by
    apply tendsto_of_seq_tendsto
    intro x hx
    have hn := (tendsto_cuspDominatedWPFilter.mp hx).1
    exact (tendsto_natCast_atTop_atTop.comp hn).const_div_atTop C
  refine ⟨L,C,c,hL,hC,hc',?_⟩
  intro Q hQ p e he hdeg happrox
  let F := huangPolynomialTest b (Polynomial.X*p)
  let R := (Q : ℝ)*L
  let val := criticalOrbitalFunctional M F R
  let err := C*((1+(Q : ℝ)^2)*e+Real.exp (-c*(Q : ℝ)))
  let polyBound := (∑ j ∈ (Polynomial.X*p).support, |(Polynomial.X*p).coeff j|)*testBound
  have hF : HuangTest F R polyBound :=
    polynomial_test_admissible b L testBound (by linarith [hL])
      hTestBound hTest (Polynomial.X*p) Q hdeg
  have hOrbRaw : ∀ᶠ gn in cuspDominatedWPFilter,
      Integrable (fun X : G.Moduli gn.1 gn.2 (fun _ => 0) => huangPrimitiveOrbital H X F R)
        (wpProbability G gn.1 gn.2) := by
    apply eventually_cuspDominatedWPFilter
    intro g n hn hr
    have hi := (WP.V5.CuspComplete.original_full_orbital_cusp_dominated_l1
      H Top MI A AC B W Slices M N g n hn hr F R polyBound hF).1
    filter_upwards [hi, hn.eventually_ge_atTop 1] with i hii hni
    have hnn : (n i : ℝ) ≠ 0 := by exact_mod_cast (show n i ≠ 0 by omega)
    apply (hii.mul_const (n i : ℝ)).congr
    exact ae_of_all _ (fun X => by dsimp only; field_simp)
  have hOrbLim : Tendsto (fun gn : ℕ × ℕ =>
      ∫ X : G.Moduli gn.1 gn.2 (fun _ => 0),
        |huangPrimitiveOrbital H X F R/(gn.2 : ℝ)-val| ∂wpProbability G gn.1 gn.2)
      cuspDominatedWPFilter (𝓝 0) := by
    apply tendsto_of_seq_tendsto
    intro x hx
    have ⟨hn,hr⟩ := tendsto_cuspDominatedWPFilter.mp hx
    exact (WP.V5.CuspComplete.original_full_orbital_cusp_dominated_l1
      H Top MI A AC B W Slices M N (fun i => (x i).1) (fun i => (x i).2)
        hn hr F R polyBound hF).2
  let d (gn : ℕ × ℕ) :=
    ∫ X : G.Moduli gn.1 gn.2 (fun _ => 0),
      |exceptionalStatistic S b X ψ/(gn.2 : ℝ)-val| ∂wpProbability G gn.1 gn.2
  have hmajor : ∀ᶠ gn in cuspDominatedWPFilter, d gn ≤ err +
      (C/(gn.2 : ℝ) + ∫ X : G.Moduli gn.1 gn.2 (fun _ => 0),
        |huangPrimitiveOrbital H X F R/(gn.2 : ℝ)-val| ∂wpProbability G gn.1 gn.2) := by
    filter_upwards [hbase,hvalid,hOrbRaw] with gn hb hv hi
    have hh := hfinite gn.1 gn.2 Q hv.1 hQ hv.2 hb.1 hb.2 p e he hdeg happrox hi
    rw [testQuotient_cancel ψ hψ] at hh
    let μ := wpProbability G gn.1 gn.2
    let _ : IsProbabilityMeasure μ := SharpFirstMoment.positive_cusps_probability
      G gn.1 gn.2 (by unfold WP.Stable; omega) (by omega)
    let Z (X : G.Moduli gn.1 gn.2 (fun _ => 0)) := exceptionalStatistic S b X ψ/(gn.2 : ℝ)
    let Y (X : G.Moduli gn.1 gn.2 (fun _ => 0)) := huangPrimitiveOrbital H X F R/(gn.2 : ℝ)
    have hZ : Integrable Z μ := hh.1.div_const _
    have hY : Integrable Y μ := hh.2.1.div_const _
    have hD : (∫ X, |Z X - Y X| ∂μ) ≤ err + C/(gn.2 : ℝ) := by
      dsimp only [Z,Y,μ,err]
      calc
        _ ≤ _ := hh.2.2
        _ = _ := by ring
    calc
      d gn ≤ ∫ X, |Z X - Y X| + |Y X-val| ∂μ := by
        apply integral_mono (hZ.sub (integrable_const val)).abs
          ((hZ.sub hY).abs.add (hY.sub (integrable_const val)).abs)
        intro X
        exact abs_sub_le _ _ _
      _ = (∫ X, |Z X-Y X| ∂μ) + (∫ X, |Y X-val| ∂μ) :=
        integral_add (hZ.sub hY).abs (hY.sub (integrable_const val)).abs
      _ ≤ _ := by
        change (∫ X, |Z X-Y X| ∂μ) + (∫ X, |Y X-val| ∂μ) ≤
          err + (C/(gn.2 : ℝ) + (∫ X, |Y X-val| ∂μ))
        linarith
  have hzero : Tendsto (fun gn : ℕ × ℕ => C/(gn.2 : ℝ) +
      ∫ X : G.Moduli gn.1 gn.2 (fun _ => 0),
        |huangPrimitiveOrbital H X F R/(gn.2 : ℝ)-val| ∂wpProbability G gn.1 gn.2)
      cuspDominatedWPFilter (𝓝 0) := by
    simpa only [zero_add] using hrem.add hOrbLim
  change limsup d cuspDominatedWPFilter ≤ err
  apply le_of_forall_pos_le_add
  intro η hη
  have hbelow : cuspDominatedWPFilter.IsBoundedUnder (· ≥ ·) d :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall
      (fun gn => integral_nonneg (fun _ => abs_nonneg _)))
  refine limsup_le_of_le hbelow.isCoboundedUnder_le ?_
  filter_upwards [hmajor, (tendsto_order.mp hzero).2 η hη] with gn hgn hηg
  exact hgn.trans (add_le_add le_rfl hηg.le)

end WP.V5.AmbientFiniteQ
