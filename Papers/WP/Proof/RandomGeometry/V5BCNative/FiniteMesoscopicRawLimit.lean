import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualRawProperLaw
import Papers.WP.Proof.RandomGeometry.V5BCNative.WPQStarClassCoupling.RawJointWindows
import Papers.WP.Proof.RandomGeometry.V5BCNative.ProperMappedWindowTV

/-! The raw finite law in the mesoscopic range carries the full WP
area, with the same q-star normalization as the infinite raw limit. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
open Set Filter MeasureTheory ProbabilityTheory WP.V5.MeasuredGeometry
open scoped Topology NNReal ENNReal UpperHalfPlane MatrixGroups

universe u v w

namespace WP.V5.Brownian.BC.WPQStarClassCoupling

open Common VertexRoot RootPrefixGluing RootPrefixGeometry
open InfiniteAreaClassLaw FiniteWPAreaLaw FiniteMarkedBorel FiniteUniformRootMark
open WP.Probability.SpineClassicalProposal WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements WP.V5.Local.QuotientClassBorel
open WP.V5.Local.AreaRootedClasses WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.Factorial WP.V5.Local.Factorial.TVProof WP.V5.Local.WindowProjective
open WP.External WP.External.HyperbolicPacking
open WP.V5.Brownian.AnalyticClosure

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {M : AmbientRealization H} {hc : CompleteAmbient M}

/-- The full actual finite WP law regarded as a local GP law
after the original deterministic distance and area scaling. -/
def finiteScaledRawProperLaw (C : QuotientClassicalGeometry) (B : SourceBundle M hc)
    (N : ℕ) (hs : WP.Stable 0 (N+2)) (a : ℝ) (ha : 0 < a) (b : ℝ≥0) : Measure ProperGP :=
  (wpGHPLaw C B 0 (N+2) hs).map (properGHPToGP ∘ properGHPRescale a ha b)

theorem realFiniteWPRawLaw_probability
    (C : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
    (B : SourceBundle M hc) (N : ℕ) (hN : 0 < N)
    (hs : WP.Stable 0 (N+2)) (W : ClassicalWPTypeSource B 0 (N+2) hs)
    (D : ClassicalFiniteWPDictionary B N hs W F) : IsProbabilityMeasure (wpGHPLaw C B 0 (N+2) hs) := by
  rw [actual_wp_strict_marked_code_class_law C hN D]
  let _ : IsProbabilityMeasure (strictMarkedLaw N) := by
    apply (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mp
    rw [strictMarkedLaw_map_val N hN]
    exact markedCodeLaw_probability ⟨0,le_rfl,Real.pi_pos⟩ N hN
  exact (Measure.isProbabilityMeasure_map_iff (measurable_finiteCodeClass C F).aemeasurable).mpr inferInstance

theorem finiteScaledRawProperLaw_probability
    (C : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
    (B : SourceBundle M hc) (N : ℕ) (hN : 0 < N)
    (hs : WP.Stable 0 (N+2)) (W : ClassicalWPTypeSource B 0 (N+2) hs)
    (D : ClassicalFiniteWPDictionary B N hs W F) (a : ℝ) (ha : 0 < a) (b : ℝ≥0) :
    IsProbabilityMeasure (finiteScaledRawProperLaw C B N hs a ha b) := by
  let _ := realFiniteWPRawLaw_probability C F B N hN hs W D
  exact (Measure.isProbabilityMeasure_map_iff
    (continuous_properGHPToGP.measurable.comp (measurable_properGHPRescale a ha b)).aemeasurable).mpr inferInstance

/-- The actual raw finite–infinite TV comparison transports any native
raw local GP limit to the finite WP spheres at the original mesoscopic scales. -/
theorem actual_finite_raw_mesoscopic_weak_of_native_weak :
    ∃ σ : ℝ, 0 < σ ∧
      ∀ (C : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
        (A : SupportedRealizations) (B : SourceBundle M hc)
        (hs : ∀ k : ℕ, WP.Stable 0 ((k+1)+2))
        (W : ∀ k : ℕ, ClassicalWPTypeSource B 0 ((k+1)+2) (hs k))
        (D : ∀ k : ℕ, ClassicalFiniteWPDictionary B (k+1) (hs k) (W k) F)
        (S : ClassicalSpineSource halfType)
        (ΩB : Type) [MeasurableSpace ΩB] (νB : Measure ΩB) [IsProbabilityMeasure νB]
        (BB : ℝ≥0 → ΩB → ℝ), IsBrownianReal BB νB →
        ∀ Z : ΩB → Path, AEMeasurable Z νB →
        (∀ᵐ ω ∂νB, ∀ t : Time, (Z ω).val t = σ * BB ⟨t.val,t.property.1⟩ ω) →
        ∀ (L : ℕ → ℝ) (hL : ∀ n, 0 < L n),
        Tendsto (fun n => L n / Real.sqrt (Real.sqrt ((n+2 : ℕ) : ℝ))) atTop (𝓝 0) →
        ∀ (ν : ProbabilityMeasure ProperGP)
          (hNative : ∀ n, IsProbabilityMeasure
            (nativeScaledRawProperLaw A S (L n)⁻¹ (inv_pos.mpr (hL n)) ((vWP*(L n)^4)⁻¹).toNNReal)),
        let V (n : ℕ) : ProbabilityMeasure ProperGP :=
          ⟨nativeScaledRawProperLaw A S (L n)⁻¹
            (inv_pos.mpr (hL n)) ((vWP*(L n)^4)⁻¹).toNNReal,hNative n⟩
        let U (n : ℕ) : ProbabilityMeasure ProperGP :=
          ⟨finiteScaledRawProperLaw C B (n+1) (hs n) (L n)⁻¹
            (inv_pos.mpr (hL n)) ((vWP*(L n)^4)⁻¹).toNNReal,
            finiteScaledRawProperLaw_probability C F B (n+1) (by omega) (hs n) (W n) (D n) _ _ _⟩
        Tendsto V atTop (𝓝 ν) → Tendsto U atTop (𝓝 ν) := by
  obtain ⟨σ,hσ,hCouple⟩ := actual_wp_qstar_growing_raw_joint_window_tv
    (G := G) (H := H) (M := M) (hc := hc)
  refine ⟨σ,hσ,?_⟩
  intro C F A B hs W D S ΩB _ νB _ BB hBB Z hZ hPath L hL hSub ν hNative V U hV
  let _ : MetricSpace ProperGP := properGPClassMetric
  have hEscape := actual_source_escape_of_any_positive_scale σ hσ halfType S ΩB νB BB hBB Z hZ hPath
  let U₀ (n : ℕ) : ProbabilityMeasure ProperGHP :=
    ⟨wpGHPLaw C B 0 ((n+1)+2) (hs n), realFiniteWPRawLaw_probability C F B (n+1) (by omega) (hs n) (W n) (D n)⟩
  let V₀ : ProbabilityMeasure ProperGHP :=
    ⟨infiniteClassLaw A S,infiniteClassLaw_probability C A S hEscape⟩
  let a (n : ℕ) := (L n)⁻¹
  let ha (n : ℕ) : 0 < a n := inv_pos.mpr (hL n)
  let b (n : ℕ) := ((vWP*(L n)^4)⁻¹).toNNReal
  let e (n : ℕ) := properGHPRescale (a n) (ha n) (b n)
  let U' (n : ℕ) := (U₀ n).map (e n)
  let V' (n : ℕ) := V₀.map (e n)
  have hMap (n : ℕ) (p : ProbabilityMeasure ProperGHP) :
      ((p.map (e n)).map properGHPToGP).toMeasure = p.toMeasure.map (properGHPToGP ∘ e n) := by
    rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
      Measure.map_map continuous_properGHPToGP.measurable (measurable_properGHPRescale _ _ _)]
  have hU (n : ℕ) : (U' n).map properGHPToGP = U n := Subtype.ext (hMap n (U₀ n))
  have hW (n : ℕ) : (V' n).map properGHPToGP = V n := Subtype.ext (hMap n V₀)
  have hWeak : Tendsto (fun n => (V' n).map properGHPToGP) atTop (𝓝 ν) := by simpa only [hW] using hV
  have hTV (r : ℕ) (_hr : 0 < r) : Tendsto (fun n => totalVariationDistance
      ((U' n).map (fun x => measuredBall x (r : ℝ≥0))).toMeasure
      ((V' n).map (fun x => measuredBall x (r : ℝ≥0))).toMeasure) atTop (𝓝 0) := by
    let R (n : ℕ) : ℝ≥0 := ⟨(r:ℝ)*L n, mul_nonneg (Nat.cast_nonneg _) (hL n).le⟩
    have hSubR : Tendsto (fun n => (R n:ℝ) / Real.sqrt (Real.sqrt ((n+2 : ℕ) : ℝ))) atTop (𝓝 0) := by
      change Tendsto (fun n => (r:ℝ)*L n / Real.sqrt (Real.sqrt ((n+2 : ℕ) : ℝ))) atTop (𝓝 0)
      simpa only [mul_div_assoc,mul_zero] using hSub.const_mul (r:ℝ)
    let J (x : ProperGHP) := measuredBall x (r:ℝ≥0)
    have hJ : Measurable J := measurable_properClosedBall _
    let g (x : Unit → CompactGHP) := x ()
    have hg : Measurable g := measurable_pi_apply ()
    have hJoint := hCouple C F A B hs W D S R hSubR ΩB νB BB hBB Z hZ hPath
      Unit (fun n _ => R n) (fun _ _ => le_rfl) a ha b
    apply squeeze_zero (fun _ => totalVariationDistance_nonneg _ _) ?_ hJoint
    intro n
    let f := scaledRawWindow (fun _ : Unit => R n) (a n) (ha n) (b n)
    have hf : Measurable f := measurable_scaledRawWindow _ _ _ _
    have he (x : ProperGHP) : g (f x) = J (e n x) := by
      change compactGHPRescale (a n) (ha n) (b n) (measuredBall x (R n)) =
        measuredBall (properGHPRescale (a n) (ha n) (b n) x) (r:ℝ≥0)
      rw [measuredBall_properGHPRescale]
      congr 2
      apply NNReal.eq
      rw [NNReal.coe_div,NNReal.coe_natCast,Real.coe_toNNReal _ (ha n).le]
      change (r:ℝ)*L n = (r:ℝ)/(L n)⁻¹
      rw [div_inv_eq_mul]
    have hEqual (p : ProbabilityMeasure ProperGHP) :
        ((p.map (e n)).map J).toMeasure = (p.toMeasure.map f).map g := by
      rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
        Measure.map_map hJ (measurable_properGHPRescale _ _ _),Measure.map_map hg hf]
      exact congrArg (Measure.map · p.toMeasure) (funext fun x => (he x).symm)
    rw [hEqual (U₀ n),hEqual V₀]
    let _ : IsProbabilityMeasure ((U₀ n).toMeasure.map f) :=
      (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
    let _ : IsProbabilityMeasure (V₀.toMeasure.map f) :=
      (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
    exact event_tv_map_le _ _ g hg
  have h := proper_law_map_tendsto_of_measured_ball_tv U' V' ν properGHPToGP hTV
    lipschitz_properGHPToGP hWeak
  simpa only [hU] using h

end WP.V5.Brownian.BC.WPQStarClassCoupling
