import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OriginalN1CutoffMean
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OldWPPhysicalRelabel

/-! The Borel probability bound for the actual distinguished old cusp
used to open a leaf in Appendix O. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

open Set MeasureTheory Filter
open scoped Classical ENNReal Topology UpperHalfPlane MatrixGroups

namespace WP.V5.CuspOpening

open WP.V5.Spectral.PlanarCutoffs
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.MeasuredGeometry WP.V5.Geometry.ConformalNormal
open WP.External WP.External.HyperbolicPacking
open WP.V5.Brownian.BC WP.V5.Brownian.BC.Geometry
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Spectral.CuspAngularNorm WP.V5.Spectral.ModifiedArea
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets

universe u v w z

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  {A : AmbientRealization H} {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) (T : MulticurveTopology.{u,v,w,z} G H)
  (MI : MirzakhaniIntegration G H T) (Slices : ClassicalBorderedSlices W)

private theorem cutoff_scale_for_error {u₀ C ε p : ℝ} (hu₀ : 1 < u₀)
    (hε : 0 < ε) (hp : 0 < p) :
    ∃ u : ℝ, u₀ ≤ u ∧ C / Real.log u ≤ ε ∧ C*resistanceFailureRate u ≤ p := by
  have ht : Tendsto resistanceFailureRate atTop (𝓝 0) := by
    apply ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).tendsto_div_nhds_zero).congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
    change Real.log u / u ^ (1/3 : ℝ) = u ^ (-1/3 : ℝ) * Real.log u
    rw [show (-1/3 : ℝ) = -(1/3) by ring,Real.rpow_neg hu,div_eq_mul_inv,mul_comm]
  have hProb : ∀ᶠ u in atTop, C*resistanceFailureRate u < p := by
    have h := ht.const_mul C
    rw [mul_zero] at h
    exact h.eventually (eventually_lt_nhds hp)
  obtain ⟨u,hu,hExp,hPr⟩ := (eventually_ge_atTop u₀ |>.and
    ((eventually_ge_atTop (Real.exp (C/ε))).and hProb)).exists
  have hLog := Real.log_le_log (Real.exp_pos (C/ε)) hExp
  rw [Real.log_exp] at hLog
  have hu1 : 1 < u := hu₀.trans_le hu
  have hEnergy : C / Real.log u ≤ ε := (div_le_iff₀ (Real.log_pos hu1)).mpr
    (by simpa only [mul_comm (Real.log u) ε] using (div_le_iff₀ hε).mp hLog)
  exact ⟨u,hu,hEnergy,hPr.le⟩

/-- A witness to the original closed-tail cutoff together with its actual
square-integrable weak gradient at the same energy bound. -/
def HasOriginalCuspH1Cutoff (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (γ : Γ) (M : NNReal) (a E : ℝ≥0∞) : Prop :=
  ∃ φ : OrbitSurface Γ → ℝ,
    LipschitzWith M φ ∧ (∀ q, φ q ∈ Icc (0:ℝ) 1) ∧
    EqOn φ 1 (closure (cuspRegion Γ normInnerCut γ)) ∧
    OrbitSurface.area Γ (Function.support φ) ≤ a ∧
    MemLp (fun q => (φ q : ℂ)) 2 (OrbitSurface.area Γ) ∧
    ∃ gx gy, IsWeakGradient Γ (fun q => (φ q : ℂ)) gx gy ∧ gradientEnergy Γ gx gy ≤ E

theorem original_cusp_cutoff_weak_h1 (Γ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] [IsFiniteMeasure (OrbitSurface.area Γ)]
    (γ : Γ) (M : NNReal) (a E : ℝ≥0∞) (hE : E ≠ ⊤)
    (hCut : HasOriginalCuspCutoff Γ γ M a E) :
    HasOriginalCuspH1Cutoff Γ γ M a E := by
  obtain ⟨φ,hLip,hRange,hOne,hA,hEn⟩ := hCut
  have hFinite : weakEnergy Γ (fun q => (φ q : ℂ)) < ⊤ := hEn.trans_lt (lt_top_iff_ne_top.mpr hE)
  unfold weakEnergy at hFinite
  simp only [iInf_lt_iff] at hFinite
  obtain ⟨gx,gy,hG,_⟩ := hFinite
  refine ⟨φ,hLip,hRange,hOne,hA,?_,gx,gy,hG,?_⟩
  · apply MemLp.of_bound (Complex.continuous_ofReal.comp hLip.continuous).aestronglyMeasurable 1
    apply Eventually.of_forall
    intro q
    change ‖(φ q : ℂ)‖ ≤ 1
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hRange q).1]
    exact (hRange q).2
  · rw [←weakEnergy_eq_gradientEnergy Γ hG]
    exact hEn

include T MI Slices in
/-- Quantitative (N.2) and qualitative (N.1) for the distinguished
original WP cusp used in the opening chart. The exceptional sets are
Borel and the constants apply to every source size at least three. -/
theorem wp_original_n1_distinguished_cutoff
    (F : ClassicalFiniteGeometrySource)
    (D : ∀ (N : ℕ) (hs : WP.Stable 0 (N+2)),
      ClassicalFiniteWPDictionary SB N hs (W.typeData 0 (N+2) hs) F)
    (hChoquet : ∀ (N : ℕ) (Q : Set FiniteTree), AnalyticSet Q →
      NullMeasurableSet Q (fixedSizeTreeMeasure 0 N))
    (hMin : NormalMinimizingSegmentComparison) (hHess : SquaredDistanceHessianComparison)
    (hBow : BowditchClosedSurfaceTriangulation) (hArea : BiLipschitzFaceAreaComparison)
    (hHeat : ClassicalHyperbolicHeatTimeOne)
    (hBishop : ∀ (X : ProperPointedMeasured) (g : SmoothRealization X),
      letI := g.charts
      letI : MetricSpace X := X.metric
      IsConnected (univ : Set X) →
      ∀ K : ℝ, 0 < K → (∀ x : X, -K ≤ gaussianCurvature g.weight x) →
      ∀ (R : ℝ), 0 < R → ∀ x : X,
        X.measure (Metric.ball x R) ≤ ENNReal.ofReal (2*Real.pi/K*(Real.cosh (Real.sqrt K*R)-1)))
    (hCap : ClosedPlanarBoundaryCapping) (hResistance : PlanarResistanceCountComparison) :
    ∃ (M : NNReal) (u₀ C₀ : ℝ), 1 < u₀ ∧ 0 < C₀ ∧
      (∀ (N : ℕ), 1 ≤ N → ∀ (hs : WP.Stable 0 (N+2)) (u : ℝ), u₀ ≤ u →
      ∃ B : Set (G.Moduli 0 (N+2) (fun _ => 0)), MeasurableSet B ∧
        wpProbability G 0 (N+2) B ≤ ENNReal.ofReal (C₀*resistanceFailureRate u) ∧
        ∀ X ∉ B,
          let C := (W.typeData 0 (N+2) hs).sourceCusps X
          letI := C.discrete
          letI := C.free
          HasOriginalCuspCutoff C.lift.group (C.atlas.generator (C.labels 0)) M
            (ENNReal.ofReal (C₀*u)) (ENNReal.ofReal (C₀ / Real.log u))) ∧
      ∀ ε p : ℝ, 0 < ε → 0 < p → ∃ a : ℝ, 0 < a ∧
      ∀ (N : ℕ), 1 ≤ N → ∀ (hs : WP.Stable 0 (N+2)),
      ∃ B : Set (G.Moduli 0 (N+2) (fun _ => 0)), MeasurableSet B ∧
        wpProbability G 0 (N+2) B ≤ ENNReal.ofReal p ∧
        ∀ X ∉ B,
          let C := (W.typeData 0 (N+2) hs).sourceCusps X
          letI := C.discrete
          letI := C.free
          HasOriginalCuspCutoff C.lift.group (C.atlas.generator (C.labels 0)) M
            (ENNReal.ofReal a) (ENNReal.ofReal ε) := by
  obtain ⟨M,u₀,E,Q,C,hu₀,hE,hQ,hC,hMean⟩ :=
    wp_original_n1_bad_label_mean W T MI Slices hMin hHess hBow hArea hHeat hBishop hCap hResistance
  let C₀ := max E (max Q (2*C))
  have hE₀ : E ≤ C₀ := le_max_left _ _
  have hQ₀ : Q ≤ C₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hC₀ : 2*C ≤ C₀ := (le_max_right _ _).trans (le_max_right _ _)
  have hC₀pos : 0 < C₀ := hE.trans_le hE₀
  have hRate : ∀ (N : ℕ), 1 ≤ N → ∀ (hs : WP.Stable 0 (N+2)) (u : ℝ), u₀ ≤ u →
      ∃ B : Set (G.Moduli 0 (N+2) (fun _ => 0)), MeasurableSet B ∧
        wpProbability G 0 (N+2) B ≤ ENNReal.ofReal (C₀*resistanceFailureRate u) ∧
        ∀ X ∉ B,
          let C := (W.typeData 0 (N+2) hs).sourceCusps X
          letI := C.discrete
          letI := C.free
          HasOriginalCuspCutoff C.lift.group (C.atlas.generator (C.labels 0)) M
            (ENNReal.ofReal (C₀*u)) (ENNReal.ofReal (C₀ / Real.log u)) := by
    intro N hN hs u hu
    let Ω := G.Moduli 0 (N+2) (fun _ => 0)
    let μ := wpProbability G 0 (N+2)
    let bad (X : Ω) (j : Fin (N+2)) :=
      let C := (W.typeData 0 (N+2) hs).sourceCusps X
      letI := C.discrete
      letI := C.free
      ¬HasOriginalCuspCutoff C.lift.group (C.atlas.generator (C.labels j)) M
        (ENNReal.ofReal (Q*u)) (ENNReal.ofReal (E/Real.log u))
    let r := resistanceFailureRate u
    have hu1 : 1 < u := hu₀.trans_le hu
    have hr : 0 ≤ r := mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.log_nonneg hu1.le)
    obtain ⟨B,hB,hSub,hPr⟩ := old_wp_root_cutoff_borel_rejection_le_physical_mean
      (D N hs) M (ENNReal.ofReal (Q*u)) (ENNReal.ofReal (E/Real.log u)) (hChoquet N)
    have h₁ : (↑(N+1) : ℝ≥0∞) ≠ 0 := by positivity
    have h₂ : (↑(N+2) : ℝ≥0∞) ≠ 0 := by positivity
    have hRate : meanBadLabelFraction μ (N+2) bad ≤ ENNReal.ofReal (C*r) :=
      hMean (N+2) (by omega) hs u hu
    let k : ℝ≥0∞ := ((N+2 : ℕ) : ℝ≥0∞)*((N+1 : ℕ) : ℝ≥0∞)⁻¹
    have hk : k ≤ 2 := by
      calc
        _ ≤ (2*((N+1 : ℕ) : ℝ≥0∞))*((N+1 : ℕ) : ℝ≥0∞)⁻¹ :=
          mul_le_mul' (by exact_mod_cast (show N+2 ≤ 2*(N+1) by omega)) le_rfl
        _ = _ := by rw [mul_assoc,ENNReal.mul_inv_cancel h₁ (ENNReal.natCast_ne_top _),mul_one]
    have hPr' : μ B ≤ k*meanBadLabelFraction μ (N+2) bad := by
      convert hPr using 1
      change k*(((N+2:ℕ):ℝ≥0∞)⁻¹ * _) = _
      dsimp only [k]
      rw [show ∀ s : ℝ≥0∞, (((N+2:ℕ):ℝ≥0∞)*((N+1:ℕ):ℝ≥0∞)⁻¹)*
        (((N+2:ℕ):ℝ≥0∞)⁻¹*s) =
           ((N+1:ℕ):ℝ≥0∞)⁻¹*(((N+2:ℕ):ℝ≥0∞)*((N+2:ℕ):ℝ≥0∞)⁻¹)*s by
          intro s; ac_rfl]
      rw [ENNReal.mul_inv_cancel h₂ (ENNReal.natCast_ne_top _),mul_one]
      congr 1
      apply lintegral_congr
      intro X
      exact congrArg (fun s : Finset (Fin (N+2)) => (s.card : ℝ≥0∞)) (by
        ext j
        simp only [Finset.mem_filter,bad])
    refine ⟨B,hB,?_,?_⟩
    · change μ B ≤ ENNReal.ofReal (C₀*r)
      calc
        _ ≤ 2*ENNReal.ofReal (C*r) := hPr'.trans (mul_le_mul' hk hRate)
        _ = ENNReal.ofReal (2*C*r) := by
          rw [mul_assoc,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
          norm_num
        _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC₀ hr)
    · intro X hX
      let C := (W.typeData 0 (N+2) hs).sourceCusps X
      let := C.discrete
      let := C.free
      have hGood : ¬ bad X 0 := fun h => hX (hSub h)
      obtain ⟨φ,hLip,hRange,hOne,hA,hEn⟩ := not_not.mp hGood
      exact ⟨φ,hLip,hRange,hOne,hA.trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hQ₀ (by linarith))),
        hEn.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hE₀ (Real.log_nonneg hu1.le)))⟩

  refine ⟨M,u₀,C₀,hu₀,hC₀pos,hRate,?_⟩
  intro ε p hε hp
  obtain ⟨u,hu,huE,huP⟩ := cutoff_scale_for_error (C:=C₀) hu₀ hε hp
  refine ⟨C₀*u,mul_pos hC₀pos (zero_lt_one.trans (hu₀.trans_le hu)),?_⟩
  intro N hN hs
  obtain ⟨B,hB,hProb,hCut⟩ := hRate N hN hs u hu
  refine ⟨B,hB,hProb.trans (ENNReal.ofReal_le_ofReal huP),?_⟩
  intro X hX
  obtain ⟨φ,hLip,hRange,hOne,hA,hEn⟩ := hCut X hX
  exact ⟨φ,hLip,hRange,hOne,hA,hEn.trans (ENNReal.ofReal_le_ofReal huE)⟩


include T MI Slices in
/-- Lemma N.1 for any fixed original cusp label. The quantitative
(N.2) and qualitative estimates give Borel exceptional sets on the
original WP source, and each actual cutoff has weak \(H^1\) regularity. -/
theorem wp_original_n1_fixed_cusp_cutoff
    (F : ClassicalFiniteGeometrySource)
    (D : ∀ (N : ℕ) (hs : WP.Stable 0 (N+2)),
      ClassicalFiniteWPDictionary SB N hs (W.typeData 0 (N+2) hs) F)
    (hChoquet : ∀ (N : ℕ) (Q : Set FiniteTree), AnalyticSet Q →
      NullMeasurableSet Q (fixedSizeTreeMeasure 0 N))
    (hMin : NormalMinimizingSegmentComparison) (hHess : SquaredDistanceHessianComparison)
    (hBow : BowditchClosedSurfaceTriangulation) (hArea : BiLipschitzFaceAreaComparison)
    (hHeat : ClassicalHyperbolicHeatTimeOne)
    (hBishop : ∀ (X : ProperPointedMeasured) (g : SmoothRealization X),
      letI := g.charts
      letI : MetricSpace X := X.metric
      IsConnected (univ : Set X) →
      ∀ K : ℝ, 0 < K → (∀ x : X, -K ≤ gaussianCurvature g.weight x) →
      ∀ (R : ℝ), 0 < R → ∀ x : X,
        X.measure (Metric.ball x R) ≤ ENNReal.ofReal (2*Real.pi/K*(Real.cosh (Real.sqrt K*R)-1)))
    (hRelabel : ClassicalWPPhysicalCuspRelabeling W)
    (hCap : ClosedPlanarBoundaryCapping) (hResistance : PlanarResistanceCountComparison) :
    ∃ (M : NNReal) (u₀ C₀ : ℝ), 1 < u₀ ∧ 0 < C₀ ∧
      (∀ (N : ℕ), 1 ≤ N → ∀ (hs : WP.Stable 0 (N+2)) (j : Fin (N+2)) (u : ℝ), u₀ ≤ u →
      ∃ B : Set (G.Moduli 0 (N+2) (fun _ => 0)), MeasurableSet B ∧
        wpProbability G 0 (N+2) B ≤ ENNReal.ofReal (C₀*resistanceFailureRate u) ∧
        ∀ X ∉ B,
          let C := (W.typeData 0 (N+2) hs).sourceCusps X
          letI := C.discrete
          letI := C.free
          HasOriginalCuspH1Cutoff C.lift.group (C.atlas.generator (C.labels j)) M
            (ENNReal.ofReal (C₀*u)) (ENNReal.ofReal (C₀ / Real.log u))) ∧
      ∀ ε p : ℝ, 0 < ε → 0 < p → ∃ a : ℝ, 0 < a ∧
      ∀ (N : ℕ), 1 ≤ N → ∀ (hs : WP.Stable 0 (N+2)) (j : Fin (N+2)),
      ∃ B : Set (G.Moduli 0 (N+2) (fun _ => 0)), MeasurableSet B ∧
        wpProbability G 0 (N+2) B ≤ ENNReal.ofReal p ∧
        ∀ X ∉ B,
          let C := (W.typeData 0 (N+2) hs).sourceCusps X
          letI := C.discrete
          letI := C.free
          HasOriginalCuspH1Cutoff C.lift.group (C.atlas.generator (C.labels j)) M
            (ENNReal.ofReal a) (ENNReal.ofReal ε) := by
  obtain ⟨M,u₀,C₀,hu₀,hC,hRate,hQual⟩ :=
    wp_original_n1_distinguished_cutoff W T MI Slices F D hChoquet
      hMin hHess hBow hArea hHeat hBishop hCap hResistance
  have hTransfer (N : ℕ) (hs : WP.Stable 0 (N+2)) (j : Fin (N+2)) (a E : ℝ)
      (B : Set (G.Moduli 0 (N+2) (fun _ => 0))) (hB : MeasurableSet B)
      (hCut : ∀ X ∉ B,
        let C := (W.typeData 0 (N+2) hs).sourceCusps X
        letI := C.discrete
        letI := C.free
        HasOriginalCuspCutoff C.lift.group (C.atlas.generator (C.labels 0)) M
          (ENNReal.ofReal a) (ENNReal.ofReal E)) :
      ∃ B' : Set (G.Moduli 0 (N+2) (fun _ => 0)), MeasurableSet B' ∧
        wpProbability G 0 (N+2) B' = wpProbability G 0 (N+2) B ∧
        ∀ X ∉ B',
          let C := (W.typeData 0 (N+2) hs).sourceCusps X
          letI := C.discrete
          letI := C.free
          HasOriginalCuspH1Cutoff C.lift.group (C.atlas.generator (C.labels j)) M
            (ENNReal.ofReal a) (ENNReal.ofReal E) := by
    obtain ⟨B',hB',hMass,hCut'⟩ := original_wp_borel_cutoff_relabel W hRelabel (N+2) hs j 0 M
      (ENNReal.ofReal a) (ENNReal.ofReal E) B hB hCut
    refine ⟨B',hB',hMass,?_⟩
    intro X hX
    let C := (W.typeData 0 (N+2) hs).sourceCusps X
    let := C.discrete
    let := C.free
    let : IsFiniteMeasure (OrbitSurface.area C.lift.group) := ⟨lt_top_iff_ne_top.mpr
      ((source_lift_total_area W hs X).trans_ne ENNReal.ofReal_ne_top)⟩
    exact original_cusp_cutoff_weak_h1 C.lift.group (C.atlas.generator (C.labels j))
      M _ _ ENNReal.ofReal_ne_top (hCut' X hX)
  refine ⟨M,u₀,C₀,hu₀,hC,?_,?_⟩
  · intro N hN hs j u hu
    obtain ⟨B,hB,hProb,hCut⟩ := hRate N hN hs u hu
    obtain ⟨B',hB',hMass,hCut'⟩ := hTransfer N hs j (C₀*u) (C₀/Real.log u) B hB hCut
    exact ⟨B',hB',hMass.trans_le hProb,hCut'⟩
  · intro ε p hε hp
    obtain ⟨a,ha,hCutoff⟩ := hQual ε p hε hp
    refine ⟨a,ha,?_⟩
    intro N hN hs j
    obtain ⟨B,hB,hProb,hCut⟩ := hCutoff N hN hs
    obtain ⟨B',hB',hMass,hCut'⟩ := hTransfer N hs j a ε B hB hCut
    exact ⟨B',hB',hMass.trans_le hProb,hCut'⟩

end WP.V5.CuspOpening
