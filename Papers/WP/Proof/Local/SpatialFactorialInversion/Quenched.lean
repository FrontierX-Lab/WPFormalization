import Papers.WP.Proof.Local.SpatialFactorialInversion.ConditionalStatistics
import Papers.WP.Proof.Local.SpatialFactorialInversion.FiniteL2
import Papers.WP.Proof.Local.SpatialBallObservables.Mean

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency.types false
universe v w
open Set MeasureTheory Filter
open scoped NNReal ENNReal BigOperators Topology
namespace WP.V5.Local.SpatialInversion
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Local.Factorial
open WP.V5.MeasuredGeometry WP.V5.Local.Joint WP.V5.Local.Statements WP.V5.Local.FactorialGroup
open WP.External WP.External.HyperbolicPacking
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
    {H : HyperbolicCurveGeometry.{0,v,w} G} {A : AmbientRealization H}
    {hcomplete : CompleteAmbient A}

/-- Exact centered finite inversion of the original spatial average. -/
theorem source_spatial_centered_factorial_inversion (B : SourceBundle A hcomplete)
    (C : QuotientClassicalGeometry) (N M : ℕ)
    (hM : ∀ Γ : SurfaceGroup, (primitiveConfigurationExact Γ (N : ℝ)).atoms.card≤M)
    (g n : ℕ) (hs : WP.Stable g n)
    (hpos : G.wpMeasure g n (fun _ => 0) univ≠0)
    (r : ℝ≥0) (hN : 4*(r : ℝ)≤(N : ℝ))
    (F : CompactGHP → ℝ) (hF : Measurable F) (hb : ∃ K : ℝ, ∀ b, |F b|≤K)
    (X : G.Moduli g n (fun _ => 0)) :
    spatialAverage B C g n hs X r F-
        (∫ Z, spatialAverage B C g n hs Z r F ∂wpProbability G g n)=
      ∑ j ∈ Finset.Icc 1 M,(j.factorial : ℝ)⁻¹ *
        (conditionalFactorialStatistic B g n hs N j (inversionWindowTest C r F hF hb N j) X-
          ∫ Z, conditionalFactorialStatistic B g n hs N j (inversionWindowTest C r F hF hb N j) Z
            ∂wpProbability G g n) := by
  let := wpProbability_isProbabilityMeasure G g n hs hpos
  let c := (primitiveBallObservable C r F hF hb) emptyConfiguration
  let T (j : ℕ) := conditionalFactorialStatistic B g n hs N j (inversionWindowTest C r F hF hb N j)
  have hi (j : ℕ) : Integrable (T j) (wpProbability G g n) := by
    have hh := conditionalFactorialStatistic_memLp B g n hs hpos N j
      (inversionWindowTest C r F hF hb N j) (measurable_inversionWindowTest C r F hF hb N j)
      (|(2 : ℝ)^j*uniformNorm (primitiveBallObservable C r F hF hb)|) (abs_nonneg _)
      (fun a => (inversionWindowTest_norm_le C r F hF hb N j a).trans (le_abs_self _)) 2
    exact hh.integrable (by norm_num)
  have he (Z : G.Moduli g n (fun _ => 0)) :
      spatialAverage B C g n hs Z r F=c+∑ j ∈ Finset.Icc 1 M,(j.factorial : ℝ)⁻¹*T j Z :=
    source_spatial_factorial_inversion B C N M hM g n hs Z r hN F hF hb
  have hm : (∫ Z, spatialAverage B C g n hs Z r F ∂wpProbability G g n)=
      c+∑ j ∈ Finset.Icc 1 M,(j.factorial : ℝ)⁻¹*(∫ Z, T j Z ∂wpProbability G g n) := by
    simp_rw [he]
    rw [integral_add (integrable_const c)
      (integrable_finsetSum (Finset.Icc 1 M) fun j _ => (hi j).const_mul _),
      integral_finsetSum _ (fun j _ => (hi j).const_mul _)]
    simp only [integral_const,integral_const_mul,measureReal_def,measure_univ,
      ENNReal.toReal_one,one_smul]
  rw [he X,hm,add_sub_add_left_eq_sub,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  exact (mul_sub _ _ _).symm

/-- Finite inversion transfers actual conditional-factorial concentration
to the original spatial-average variance. The genuine covariance estimates
remain explicit paper-OWN hypotheses; none is a new Source/result field. -/
theorem source_spatial_variance_zero_of_factorial_concentration
    (B : SourceBundle A hcomplete) (C : QuotientClassicalGeometry)
    (g n : ℕ → ℕ) (hs : ∀ k, WP.Stable (g k) (n k))
    (hpos : ∀ k, G.wpMeasure (g k) (n k) (fun _ => 0) univ≠0)
    (hV : ∀ N : ℕ, 0<N → ∀ j : ℕ, 1≤j →
      ∀ f : WindowTuple (N : ℝ) j → ℝ, Measurable f → (∃ K : ℝ, ∀ a, ‖f a‖≤K) →
      Tendsto (fun k => ∫ X,
        (conditionalFactorialStatistic B (g k) (n k) (hs k) N j f X-
          ∫ Z, conditionalFactorialStatistic B (g k) (n k) (hs k) N j f Z
            ∂wpProbability G (g k) (n k))^2 ∂wpProbability G (g k) (n k)) atTop (𝓝 0))
    (r : ℝ≥0) (F : CompactGHP → ℝ) (hF : Measurable F) (hb : ∃ K : ℝ, ∀ b, |F b|≤K) :
    Tendsto (fun k => ∫ X,
      (spatialAverage B C (g k) (n k) (hs k) X r F-
        ∫ Z, spatialAverage B C (g k) (n k) (hs k) Z r F ∂wpProbability G (g k) (n k))^2
      ∂wpProbability G (g k) (n k)) atTop (𝓝 0) := by
  obtain ⟨N,hN'⟩ := exists_nat_ge (4*(r : ℝ)+1)
  have hN : 4*(r : ℝ)≤(N : ℝ) := by linarith
  have hNpos : 0<N := by
    have : (0 : ℝ)<N := by nlinarith [r.property]
    exact_mod_cast this
  obtain ⟨M,hM⟩ := exists_common_actual_primitive_cap N
  let μ (k : ℕ) := wpProbability G (g k) (n k)
  let (k : ℕ) : IsProbabilityMeasure (μ k) :=
    wpProbability_isProbabilityMeasure G (g k) (n k) (hs k) (hpos k)
  let f (j : ℕ) := inversionWindowTest C r F hF hb N j
  let T (j k : ℕ) := conditionalFactorialStatistic B (g k) (n k) (hs k) N j (f j)
  let V (j k : ℕ) := fun X => T j k X-(∫ Z, T j k Z ∂μ k)
  have hmem (j : ℕ) (k : ℕ) : MemLp (V j k) 2 (μ k) := by
    have ht := conditionalFactorialStatistic_memLp B (g k) (n k) (hs k) (hpos k) N j
      (f j) (measurable_inversionWindowTest C r F hF hb N j)
      (|(2 : ℝ)^j*uniformNorm (primitiveBallObservable C r F hF hb)|) (abs_nonneg _)
      (fun a => (inversionWindowTest_norm_le C r F hF hb N j a).trans (le_abs_self _)) 2
    exact ht.sub (memLp_const _)
  have hlim (j : ℕ) (hj : j∈Finset.Icc 1 M) :
      Tendsto (fun k => ∫ X, (V j k X)^2 ∂μ k) atTop (𝓝 0) :=
    hV N hNpos j (Finset.mem_Icc.mp hj).1 (f j)
      (measurable_inversionWindowTest C r F hF hb N j)
      ⟨_,fun a => (inversionWindowTest_norm_le C r F hF hb N j a).trans (le_abs_self _)⟩
  have ht := finite_weighted_l2_tendsto_zero (Finset.Icc 1 M)
    (fun j => (j.factorial : ℝ)⁻¹) μ V (fun j _ k => hmem j k) hlim
  have he (k : ℕ) :
      (fun X => (spatialAverage B C (g k) (n k) (hs k) X r F-
        ∫ Z, spatialAverage B C (g k) (n k) (hs k) Z r F ∂μ k)^2)=
      (fun X => (∑ j ∈ Finset.Icc 1 M,(j.factorial : ℝ)⁻¹*V j k X)^2) := by
    funext X
    exact congrArg (fun x : ℝ => x^2)
      (source_spatial_centered_factorial_inversion B C N M hM (g k) (n k) (hs k) (hpos k) r hN F hF hb X)
  convert ht using 1
  funext k
  exact congrArg (fun f : G.Moduli (g k) (n k) (fun _ => 0) → ℝ => ∫ X, f X ∂μ k) (he k)

/-- Genuine quenched L2 handoff for the original physical spatial average.
The annealed TV and conditional-factorial variance estimates remain the
explicit paper-OWN inputs. All actual measurability, caps and finite inversion
are supplied internally, and no new probability/variance interface is used. -/
theorem source_quenched_l2_of_factorial_concentration
    (B : SourceBundle A hcomplete) (C : QuotientClassicalGeometry)
    (g n : ℕ → ℕ) (hs : ∀ k, WP.Stable (g k) (n k))
    (hpos : ∀ k, G.wpMeasure (g k) (n k) (fun _ => 0) univ≠0)
    (hV : ∀ N : ℕ, 0<N → ∀ j : ℕ, 1≤j →
      ∀ f : WindowTuple (N : ℝ) j → ℝ, Measurable f → (∃ K : ℝ, ∀ a, ‖f a‖≤K) →
      Tendsto (fun k => ∫ X,
        (conditionalFactorialStatistic B (g k) (n k) (hs k) N j f X-
          ∫ Z, conditionalFactorialStatistic B (g k) (n k) (hs k) N j f Z
            ∂wpProbability G (g k) (n k))^2 ∂wpProbability G (g k) (n k)) atTop (𝓝 0))
    (r : ℝ≥0) (ν : Measure CompactGHP) [IsProbabilityMeasure ν]
    (htv : Tendsto (fun k => totalVariationDistance (wpBallLaw B C (g k) (n k) (hs k) r) ν)
      atTop (𝓝 0))
    (F : CompactGHP → ℝ) (hF : Measurable F) (hb : ∃ K : ℝ, ∀ b, |F b|≤K) :
    (∀ k, MemLp (fun X => spatialAverage B C (g k) (n k) (hs k) X r F-
      ∫ b, F b ∂ν) 2 (wpProbability G (g k) (n k))) ∧
    Tendsto (fun k => ∫ X,
      (spatialAverage B C (g k) (n k) (hs k) X r F-∫ b, F b ∂ν)^2
      ∂wpProbability G (g k) (n k)) atTop (𝓝 0) := by
  obtain ⟨K₀,hK₀⟩ := hb
  let K := |K₀|
  have hK : 0≤K := abs_nonneg K₀
  have hbound : ∀ b, |F b|≤K := fun b => (hK₀ b).trans (le_abs_self K₀)
  let μ (k : ℕ) := wpProbability G (g k) (n k)
  let (k : ℕ) : IsProbabilityMeasure (μ k) :=
    wpProbability_isProbabilityMeasure G (g k) (n k) (hs k) (hpos k)
  let a (k : ℕ) := fun X => spatialAverage B C (g k) (n k) (hs k) X r F
  let m (k : ℕ) := ∫ X, a k X ∂μ k
  let c := ∫ b, F b ∂ν
  have hmem (k : ℕ) (d : ℝ) : MemLp (fun X => a k X-d) 2 (μ k) :=
    SpatialBall.centered_spatialAverage_memLp B C (g k) (n k) (hs k) r (hpos k) F hF K hbound d 2
  refine ⟨fun k => hmem k c,?_⟩
  have hv : Tendsto (fun k => ∫ X, (a k X-m k)^2 ∂μ k) atTop (𝓝 0) :=
    source_spatial_variance_zero_of_factorial_concentration B C g n hs hpos hV r F hF ⟨K,hbound⟩
  have ha : Tendsto (fun k => |m k-c|) atTop (𝓝 0) :=
    squeeze_zero (fun _ => abs_nonneg _)
      (fun k => SpatialBall.wp_mean_error_le_two_mul_tv B C (g k) (n k) (hs k) r
        (hpos k) ν F hF K hK hbound)
      (by simpa only [mul_zero] using htv.const_mul (2*K))
  have hsquare : Tendsto (fun k => (m k-c)^2) atTop (𝓝 0) := by
    simpa only [sq_abs,zero_pow (by norm_num : (2 : ℕ)≠0)] using ha.pow 2
  have hlim : Tendsto (fun k => 2*(∫ X, (a k X-m k)^2 ∂μ k)+2*(m k-c)^2)
      atTop (𝓝 0) := by
    simpa only [mul_zero,zero_add] using (hv.const_mul 2).add (hsquare.const_mul 2)
  have hle (k : ℕ) : (∫ X, (a k X-c)^2 ∂μ k)≤
      2*(∫ X, (a k X-m k)^2 ∂μ k)+2*(m k-c)^2 := by
    have hi := ((hmem k (m k)).integrable_sq.const_mul 2).add
      (integrable_const (2*(m k-c)^2))
    calc
      _ ≤ ∫ X, 2*(a k X-m k)^2+2*(m k-c)^2 ∂μ k :=
        integral_mono (hmem k c).integrable_sq hi
          (fun X => by nlinarith [sq_nonneg (a k X-2*m k+c)])
      _ = _ := by
        rw [integral_add ((hmem k (m k)).integrable_sq.const_mul 2)
          (integrable_const (2*(m k-c)^2)),integral_const_mul,integral_const]
        simp only [measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
  exact squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) hle hlim

end WP.V5.Local.SpatialInversion
