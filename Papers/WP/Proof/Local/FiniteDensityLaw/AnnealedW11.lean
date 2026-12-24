import Papers.WP.Proof.Local.FiniteDensityLaw.QuenchedW11
import Papers.WP.Proof.Local.ParameterWindowLaw.TV
import Papers.WP.Proof.Local.AreaRootedBalls.FrickeLaw
import Mathlib.Topology.Order.LiminfLimsup

/-! From the literal supremum-test conclusion of W.11 to (20.1) for
the same source probability and the same full subgroup law. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4500000

universe v w z
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal

namespace WP.V5.Local.FiniteDensityLaw
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.Statements
open WP.V5.Local.Factorial WP.V5.Local.SpatialInversion WP.V5.Local.ParameterLaw
open WP.V5.Local.PrimitiveRecovery WP.V5.Local.AreaRootedBalls WP.V5.Local.SurfaceRooting
open WP.V5.Local.InvariantLaw WP.V5.Local.DoubleSurface WP.V5.Local.SamplingFamily
open WP.V5.Local.HyperbolicLaw WP.V5.Stage1.NativeQuotient WP.V5.Local.FactorialGroup
open WP.V5.RawFibre WP.V5.MeasuredGeometry

private theorem window_factorial_mass_le (R : ℝ) (j M : ℕ)
    (hM : ∀ Γ : SurfaceGroup, (primitiveConfigurationExact Γ R).atoms.card ≤ M)
    (ν : Measure SurfaceGroup) [IsProbabilityMeasure ν] :
    (expectedFactorialMeasure (ν.map (fun Γ => primitiveConfigurationExact Γ R)) j).real univ ≤
      (M.descFactorial j : ℝ) := by
  let _ : IsProbabilityMeasure (ν.map (fun Γ => primitiveConfigurationExact Γ R)) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_primitiveConfigurationExact R).aemeasurable).mpr inferInstance
  have h := ExpectedProof.expectedFactorialMeasure_univ_le
    (ν.map (fun Γ => primitiveConfigurationExact Γ R)) M
    (actual_primitive_law_cap_real ν R M hM) j
  simpa only [measureReal_def, ENNReal.toReal_natCast] using
    (ENNReal.toReal_mono (ENNReal.natCast_ne_top _) h)

private theorem bounded_window_test_integral (R : ℝ) (j : ℕ)
    (ν : Measure (Fin j → PSL2)) [IsFiniteMeasure ν]
    (f : BorelWindowTest R j) (hf : ∀ a, |f.val a| ≤ 1) :
    |∫ a, extendWindowTest f.val a ∂ν| ≤ ν.real univ := by
  have hb (a : Fin j → PSL2) : ‖extendWindowTest f.val a‖ ≤ 1 :=
    extendWindowTest_bound f.val 1 zero_le_one
      (fun x => by simpa only [Real.norm_eq_abs] using hf x) a
  simpa only [Real.norm_eq_abs, one_mul] using
    (norm_integral_le_of_norm_le_const (μ := ν) (Eventually.of_forall hb))

private theorem primitive_tv_of_w11_test_limsup
    (ρ : ℕ → Measure SurfaceGroup) (hρ : ∀ k, IsProbabilityMeasure (ρ k))
    (η : Measure SurfaceGroup) [IsProbabilityMeasure η] (N : ℕ)
    (hW : ∀ (j : ℕ), 0 < j → limsup (fun k => sSup {b : ℝ |
      ∃ f : BorelWindowTest (N : ℝ) j, (∀ a, |f.val a| ≤ 1) ∧
      b = |(∫ a, extendWindowTest f.val a ∂expectedFactorialMeasure
        ((ρ k).map (fun Γ => primitiveConfigurationExact Γ (N : ℝ))) j) -
        ∫ a, extendWindowTest f.val a ∂expectedFactorialMeasure
          (η.map (fun Γ => primitiveConfigurationExact Γ (N : ℝ))) j|}) atTop = 0) :
    Tendsto (fun k => totalVariationDistance
      ((ρ k).map (fun Γ => primitiveConfigurationExact Γ (N : ℝ)))
      (η.map (fun Γ => primitiveConfigurationExact Γ (N : ℝ)))) atTop (𝓝 0) := by
  apply actual_primitive_tv_of_factorial_tv ρ hρ η N
  intro j hj
  let _ (k : ℕ) : IsProbabilityMeasure (ρ k) := hρ k
  let m (k : ℕ) := expectedFactorialMeasure
    ((ρ k).map (fun Γ => primitiveConfigurationExact Γ (N : ℝ))) j
  let m₀ := expectedFactorialMeasure (η.map (fun Γ => primitiveConfigurationExact Γ (N : ℝ))) j
  let _ (k : ℕ) : IsFiniteMeasure (m k) := actual_expected_factorial_finite (ρ k) (N : ℝ) j
  let _ : IsFiniteMeasure m₀ := actual_expected_factorial_finite η (N : ℝ) j
  let a (k : ℕ) (f : BorelWindowTest (N : ℝ) j) := ∫ x, extendWindowTest f.val x ∂m k
  let a₀ (f : BorelWindowTest (N : ℝ) j) := ∫ x, extendWindowTest f.val x ∂m₀
  let V (k : ℕ) := {b : ℝ | ∃ f : BorelWindowTest (N : ℝ) j,
    (∀ x, |f.val x| ≤ 1) ∧ b = |a k f - a₀ f|}
  apply actual_factorial_tv_of_uniform_reference ρ hρ η N j a a₀
    (fun _ _ _ => rfl) (fun _ _ => rfl)
  intro ε hε
  obtain ⟨M,hM⟩ := exists_common_actual_primitive_cap_real (N : ℝ)
  have hBounds (k : ℕ) (b : ℝ) (hb : b ∈ V k) : b ≤ 2*(M.descFactorial j : ℝ) := by
    obtain ⟨f,hf,rfl⟩ := hb
    have hm := (bounded_window_test_integral (N : ℝ) j (m k) f hf).trans
      (window_factorial_mass_le (N : ℝ) j M hM (ρ k))
    have h₀ := (bounded_window_test_integral (N : ℝ) j m₀ f hf).trans
      (window_factorial_mass_le (N : ℝ) j M hM η)
    change |a k f| ≤ _ at hm
    change |a₀ f| ≤ _ at h₀
    rw [sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    linarith
  let f₀ : BorelWindowTest (N : ℝ) j := ⟨fun _ => 0,measurable_const,0,le_rfl,by simp⟩
  have hne (k : ℕ) : (V k).Nonempty := ⟨_,f₀,by simp [f₀],rfl⟩
  have hSup (k : ℕ) : sSup (V k) ≤ 2*(M.descFactorial j : ℝ) :=
    csSup_le (hne k) (hBounds k)
  have hlim : limsup (fun k => sSup (V k)) atTop = 0 := hW j hj
  have hSmall : ∀ᶠ k in atTop, sSup (V k) < ε := eventually_lt_of_limsup_lt
    (hlim.trans_lt hε) (isBoundedUnder_of_eventually_le (Eventually.of_forall hSup))
  filter_upwards [hSmall] with k hk
  intro f hf
  exact (le_csSup ⟨_,hBounds k⟩ ⟨f,hf,rfl⟩).trans hk.le

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
  {H : HyperbolicCurveGeometry.{0,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}

/-- The exact W.11 error contracts to (20.1) at every real physical
radius. The finite factorial caps justify reversing the supremum estimate. -/
theorem wp_ball_tv_of_w11_limsup (B : SourceBundle A hc) (C : QuotientClassicalGeometry)
    (gs ns : ℕ → ℕ) (hs : ∀ k, WP.Stable (gs k) (ns k))
    (η : Measure SurfaceGroup) [IsProbabilityMeasure η]
    (hW : ∀ (N j : ℕ), 0 < j → limsup (fun k => sSup {b : ℝ |
      ∃ f : BorelWindowTest (N : ℝ) j, (∀ a, |f.val a| ≤ 1) ∧
      b = |prelimitWindowIntegral B (gs k) (ns k) (hs k) N j f.val -
        ∫ a, extendWindowTest f.val a ∂expectedFactorialMeasure
          (η.map (fun Γ => primitiveConfigurationExact Γ (N : ℝ))) j|}) atTop = 0)
    (r : ℝ≥0) :
    Tendsto (fun k => totalVariationDistance
      (wpBallLaw B C (gs k) (ns k) (hs k) r)
      (ballLaw C (unframedQuotientLaw C η) r)) atTop (𝓝 0) := by
  let ρ (k : ℕ) := surfaceRootedWPLaw B (gs k) (ns k) (hs k)
  have hρ (k : ℕ) : IsProbabilityMeasure (ρ k) :=
    surfaceRootedWPLaw_isProbability B (gs k) (ns k) (hs k)
      (WP.V5.FiniteMean.actual_wp_mass_nonzero (gs k) (ns k) (hs k))
  have hPrim (N : ℕ) := primitive_tv_of_w11_test_limsup ρ hρ η N (by
    intro j hj
    simpa only [ρ,source_expected_factorial_eq_prelimit,prelimitWindowIntegral] using hW N j hj)
  simpa only [ρ,wpBallLaw_eq_rooted_surface_pushforward,unframedQuotientLaw_ballLaw] using
    actual_ball_tv_of_primitive_tv C ρ hρ η hPrim r


variable (A) (T : MulticurveTopology.{0,v,w,z} G H) (AC : AmbientCurveCompatibility A T)
  (B : SourceBundle A AC.complete_domain) (W : ClassicalWPSource B)
  (MI : MirzakhaniIntegration G H T) (S : ClassicalBorderedSlices W)

include MI in
/-- Equations (20.1) and (20.2) on one native IRS, with the original WP draw
and the ordinary zero-slice Fricke root kernel made explicit in (20.1). -/
theorem exists_same_actual_fricke_wp_ball_tv_w11 :
    ∃ η : {lam : ℝ // 0 < lam} → Measure SurfaceGroup,
      ∀ p : {lam : ℝ // 0 < lam},
        let C := quotientClassicalGeometry
        let L := unframedQuotientLaw C (η p)
        IsSurfaceIRS (η p) ∧ IsUnimodularHyperbolicLaw C L ∧ QuenchedAt B C p.val L ∧
        (∀ L' : Measure (HyperbolicClass C), AnnealedAt B C p.val L' → L' = L) ∧
        ∀ (gs ns : ℕ → ℕ) (hs : ∀ k, WP.Stable (gs k) (ns k)),
          Tendsto gs atTop atTop →
          Tendsto (fun k => cuspDensity (gs k) (ns k)) atTop (𝓝 p.val) →
          ∀ r : ℝ≥0,
            Tendsto (fun k =>
              let D := S.typeSource (gs k) (ns k) (hs k)
              let P₀ := (W.typeData (gs k) (ns k) (hs k)).referencePeripheral
              totalVariationDistance
                ((wpProbability G (gs k) (ns k)).bind (fun X =>
                  (zeroFrickeRootLaw P₀ D.family.zero
                    ((D.toOriginal (fun _ => 0) (fun _ => le_rfl)).symm X)).map
                    (fun Γ => quotientBall C Γ r))) (ballLaw C L r)) atTop (𝓝 0) := by
  obtain ⟨η,hη⟩ := exists_actual_quenched_uniform_factorial_limit_w11 A T AC B W MI S
  refine ⟨η,fun p => ?_⟩
  obtain ⟨hIRS,hA,hMTP,hQ,hW⟩ := hη p
  refine ⟨hIRS,hMTP,hQ,?_,fun gs ns hs hg hd r => ?_⟩
  · intro L' hL'
    exact annealedAt_at_most_one B quotientClassicalGeometry p.val p.property.le
      L' _ hL' hA
  · let _ := hIRS.1
    have hTV := wp_ball_tv_of_w11_limsup B quotientClassicalGeometry gs ns hs (η p)
      (fun N j hj => (hW gs ns hs hg hd (N : ℝ) (Nat.cast_nonneg N) j hj).1) r
    simp_rw [wpBallLaw_eq_fricke_bind (S.typeSource _ _ _) _ r] at hTV
    exact hTV

end WP.V5.Local.FiniteDensityLaw
