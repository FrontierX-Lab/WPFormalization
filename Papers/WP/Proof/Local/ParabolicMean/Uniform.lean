import Papers.WP.Proof.Local.ParabolicMean.Source

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
universe v w
open Set MeasureTheory Filter
open scoped Topology UpperHalfPlane MatrixGroups
namespace WP.V5.Local.ParabolicMean
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Stage1.AnnularBound
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
  {H : HyperbolicCurveGeometry.{0,v,w} G} {A : AmbientRealization H}
  {hcomplete : CompleteAmbient A}

/-- Actual source integral, ONE eventual index before ALL positive orders
and all unit-bounded Borel WINDOW tests. This internal analytic bridge is
instantiated below by genuine density hypotheses; no coefficient-limit field
is added to any source. -/
theorem uniform_source_parabolic_of_coefficient (B : SourceBundle A hcomplete)
    (g n : ℕ → ℕ) (hs : ∀ k,WP.Stable (g k) (n k)) (c : ℝ)
    (hc : Tendsto (fun k => cuspCoefficient (g k) (n k)) atTop (𝓝 c)) (R : ℝ) :
    ∀ ε : ℝ,0<ε → ∀ᶠ k in atTop, ∀ j : ℕ,0<j →
      ∀ f : WindowTuple R j → ℝ,Measurable f → (∀ a,|f a|≤1) →
      |(∫ X : G.Moduli (g k) (n k) (fun _ => 0),
        ((area (B.group (g k) (n k) (hs k) X) univ).toReal)⁻¹ *
          ((n k:ℝ)*parabolicWindowFibre R j f) ∂wpProbability G (g k) (n k))-
        c*parabolicWindowFibre R j f|<ε := by
  obtain ⟨K,hK,hBounds⟩ := uniform_positive_parabolic_bound R
  intro ε hε
  have ht : Tendsto (fun k => K*|cuspCoefficient (g k) (n k)-c|) atTop (𝓝 (0:ℝ)) := by
    simpa only [sub_self,abs_zero,mul_zero] using (hc.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => c) atTop (𝓝 c))).abs.const_mul K
  filter_upwards [ht.eventually (Iio_mem_nhds hε)] with k hk
  intro j hj f hf hbound
  rw [actual_wp_parabolic_integral]
  calc
    |cuspCoefficient (g k) (n k)*parabolicWindowFibre R j f-c*parabolicWindowFibre R j f|
        = |cuspCoefficient (g k) (n k)-c| *|parabolicWindowFibre R j f| := by rw [←sub_mul,abs_mul]
    _ ≤ |cuspCoefficient (g k) (n k)-c| *K :=
      mul_le_mul_of_nonneg_left (hBounds j hj f hf hbound) (abs_nonneg _)
    _ = K*|cuspCoefficient (g k) (n k)-c| := mul_comm _ _
    _ < ε := hk

/-- Original finitepositive AND zero-density regime. The limit and error
are uniform before ALL positive j and all original bounded Borel tests. -/
theorem uniform_source_parabolic_finite_density (B : SourceBundle A hcomplete)
    (g n : ℕ → ℕ) (hs : ∀ k,WP.Stable (g k) (n k)) (lam : ℝ) (hlam : 0≤lam)
    (hg : Tendsto g atTop atTop)
    (hd : Tendsto (fun k => (n k:ℝ)/(g k:ℝ)) atTop (𝓝 lam)) (R : ℝ) :
    ∀ ε : ℝ,0<ε → ∀ᶠ k in atTop, ∀ j : ℕ,0<j →
      ∀ f : WindowTuple R j → ℝ,Measurable f → (∀ a,|f a|≤1) →
      |(∫ X : G.Moduli (g k) (n k) (fun _ => 0),
        ((area (B.group (g k) (n k) (hs k) X) univ).toReal)⁻¹ *
          ((n k:ℝ)*parabolicWindowFibre R j f) ∂wpProbability G (g k) (n k))-
        (lam/(2*Real.pi*(2+lam)))*parabolicWindowFibre R j f|<ε :=
  uniform_source_parabolic_of_coefficient B g n hs _
    (coefficient_tendsto_finite_density g n hs lam hlam hg hd) R

/-- Infinity endpoint via TRUE cusp proportion and actual complexity growth,
allowing genus0 throughout. No real n/0 or desired coefficient limit is used. -/
theorem uniform_source_parabolic_infinite_proportion (B : SourceBundle A hcomplete)
    (g n : ℕ → ℕ) (hs : ∀ k,WP.Stable (g k) (n k))
    (hT : Tendsto (fun k => 2*g k+n k) atTop atTop)
    (hp : Tendsto (fun k => cuspProportion (g k) (n k)) atTop (𝓝 1)) (R : ℝ) :
    ∀ ε : ℝ,0<ε → ∀ᶠ k in atTop, ∀ j : ℕ,0<j →
      ∀ f : WindowTuple R j → ℝ,Measurable f → (∀ a,|f a|≤1) →
      |(∫ X : G.Moduli (g k) (n k) (fun _ => 0),
        ((area (B.group (g k) (n k) (hs k) X) univ).toReal)⁻¹ *
          ((n k:ℝ)*parabolicWindowFibre R j f) ∂wpProbability G (g k) (n k))-
        (1/(2*Real.pi))*parabolicWindowFibre R j f|<ε :=
  uniform_source_parabolic_of_coefficient B g n hs _
    (coefficient_tendsto_infinite_proportion g n hs hT hp) R

end WP.V5.Local.ParabolicMean
