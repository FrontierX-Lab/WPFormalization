import Papers.WP.Proof.Geometry.ActualCuspCutoff.SphericalTriangleGraph
import Papers.WP.Proof.Geometry.ActualCuspCutoff.FilledSphereTopology
import Papers.WP.Proof.Geometry.ActualCuspCutoff.QuotientHeatOutput
import Papers.WP.Proof.Geometry.ActualCuspCutoff.BadCuspMean
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OldWPCutoffCyclicMean

/-! Appendix N.3. Use the original triangulations, heat averages and
physical cusp labels in the same weak-energy and failure-count proof. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000

open Set Metric MeasureTheory
open scoped Classical UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.CuspOpening

open WP.V5.Spectral.PlanarCutoffs
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.SourceCuspFilling WP.V5.Spectral.ActualFilledNormal
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Spectral.CuspAngularNorm
open WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Geometry.ConformalNormal WP.V5.MeasuredGeometry

/-- The standard time-one hyperbolic heat kernel. The old quotient
output is the literal projected average, whose remaining classical
properties are regularity, the variance identity and form contraction. -/
def ClassicalHyperbolicHeatTimeOne : Prop :=
  ∃ (κ : ℍ → Measure ℍ) (k : ℍ → ℍ → ℝ≥0∞),
    IsProbabilityMeasure (κ UpperHalfPlane.I) ∧
    (∀ (A : SL(2,ℝ)) (p : ℍ), κ (A • p) = Measure.map (fun z => A • z) (κ p)) ∧
    Measurable (Function.uncurry k) ∧ (∀ p, κ p = volume.withDensity (k p)) ∧
    (∀ p q, k p q = k q p) ∧ (∀ (A : SL(2,ℝ)) p q, k (A • p) (A • q) = k p q) ∧
    ∀ (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
      (f : OrbitSurface Γ → ℝ), Measurable f → (∀ q, f q ∈ Icc (0:ℝ) 1) →
      MemLp (fun q => (f q:ℂ)) 2 (OrbitSurface.area Γ) →
      weakEnergy Γ (fun q => (f q : ℂ)) < ⊤ →
      let u := oldQuotientHeatOutput Γ κ f
      ContDiffOn ℝ 1 (originalRealLift Γ u) upperPlane ∧
      (∀ z : ℍ, ∃ D : ℝ → ℝ, IntervalIntegrable D volume 0 1 ∧
        oldQuotientHeatOutput Γ κ (fun q => (f q)^2) (OrbitSurface.projection Γ z) -
            (u (OrbitSurface.projection Γ z))^2 = 2 * ∫ t in (0:ℝ)..1, D t ∧
        ∀ t ∈ Icc (0:ℝ) 1, originalGradientNormSq Γ u z ≤ Real.exp (2*t)*D t) ∧
      weakEnergy Γ (fun q => (u q : ℂ)) ≤ weakEnergy Γ (fun q => (f q : ℂ))

/-- The ordinary finite planar graph resistance lemma, with unit
conductance on each actual unoriented edge. -/
def PlanarResistanceCountComparison : Prop :=
  ∀ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    HasPlanarGraphDrawing G → (∀ v, G.degree v ≤ d) →
    ∀ u : ℝ, 1 ≤ u →
      ((resistanceFailureVertices G c u).card : ℝ≥0∞) ≤
        ENNReal.ofReal (c⁻¹*resistanceFailureRate u)*(Fintype.card V : ℝ≥0∞)

/-- The good-vertex result produces the exact intrinsic old cutoff on
the same named cusp, with the global Lipschitz and original weak-energy
and hyperbolic support budgets of (N.2). -/
theorem actual_filled_smoothed_cutoff_from_bowditch
    (hMin : NormalMinimizingSegmentComparison) (hHess : SquaredDistanceHessianComparison)
    (hBow : BowditchClosedSurfaceTriangulation) (hArea : BiLipschitzFaceAreaComparison)
    (hHeat : ClassicalHyperbolicHeatTimeOne)
    (hBishop : ∀ (X : ProperPointedMeasured) (g : SmoothRealization X),
      letI := g.charts
      letI : MetricSpace X := X.metric
      IsConnected (univ : Set X) →
      ∀ K : ℝ, 0 < K → (∀ x : X, -K ≤ gaussianCurvature g.weight x) →
      ∀ (R : ℝ), 0 < R → ∀ x : X,
        X.measure (ball x R) ≤ ENNReal.ofReal (2*Real.pi/K*(Real.cosh (Real.sqrt K*R)-1))) :
    ∃ (A L M : NNReal) (D P : ℝ) (dv dc : ℕ),
      0 < P ∧ ∀ c : ℝ, 0 < c →
      ∃ u₀ E Q : ℝ, 1 < u₀ ∧ 0 < E ∧ 0 ≤ Q ∧
      ∀ (Γ : SurfaceGroup) (n : ℕ) (C : LabelledCuspGeometry Γ n),
      letI := C.discrete
      letI := C.free
      letI : MeasurableSpace (FilledPoint C.lift.group) := borel _
      ∀ root : FilledPoint C.lift.group,
        let X := sourcePointed C root
        letI : MetricSpace X := X.metric
        ∃ T : ClosedSurfaceTriangulation X A L D,
        letI := T.vertexFinite
        let G := triangleOneSkeleton T.vertices
        (Fintype.card T.Vertex : ℝ≥0∞) ≤ ENNReal.ofReal P * areaMeasure (actualWeight C) univ ∧
        (∀ v, G.degree v ≤ 2*dv) ∧
        ∃ assign : Fin n → T.Vertex,
          (∀ v, ((Finset.univ : Finset (Fin n)).filter (fun j => assign j = v)).card ≤ dc) ∧
          ∀ (j : Fin n) (u : ℝ), u₀ ≤ u →
            assign j ∉ resistanceFailureVertices G c u →
            HasOriginalCuspCutoff C.lift.group (C.atlas.generator (C.labels j)) M
              (ENNReal.ofReal (Q*u)) (ENNReal.ofReal (E/Real.log u)) := by
  obtain ⟨κ,k,hBase,hIso,hMk,hDens,hSym,hDiag,hFHeat⟩ := hHeat
  let α : ℝ := 1/8
  have hα₀ : 0 < α := by norm_num [α]
  have hα : α < 1/2 := by norm_num [α]
  obtain ⟨R,hR,M,hSmooth⟩ := old_quotient_heat_output_smoothed_cutoff κ hBase hIso
    k hMk hDens hSym hDiag α hα₀ hα
  obtain ⟨A,L,D,P,dv,dc,_hA,_hL,_hD,hP,hTri⟩ :=
    actual_filled_presmoothing_from_bowditch hMin hHess hBow hArea hBishop R hR.le
  refine ⟨A,L,M,D,P,dv,dc,hP,?_⟩
  intro c hc
  obtain ⟨u₀,E,Q,hu₀,hE,hQ,hGood⟩ := hTri c hc
  let d := (1-2*α)⁻¹^2
  have hd : 0 < d := by dsimp [d]; positivity
  refine ⟨u₀,d*E,α⁻¹*Q,hu₀,mul_pos hd hE,mul_nonneg (inv_nonneg.mpr hα₀.le) hQ,?_⟩
  intro Γ n C
  let := C.discrete
  let := C.free
  let : MeasurableSpace (FilledPoint C.lift.group) := borel _
  intro root
  dsimp only
  obtain ⟨T,hSize,hDeg,assign,hMult,hCut⟩ := hGood Γ n C root
  let _ := T.vertexFinite
  let G := triangleOneSkeleton T.vertices
  refine ⟨T,hSize,hDeg,assign,hMult,?_⟩
  intro j u hu hFail
  have hB : ∃ B : Finset T.Vertex, (B.card : ℝ) ≤ c⁻¹*u ∧
      ENNReal.ofReal (c*Real.log u) ≤ effectiveResistance G (assign j) B := by
    by_contra h
    exact hFail (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  obtain ⟨B,hBcard,hBres⟩ := hB
  obtain ⟨f,hCont,hRange,hPlateau,hL2,hEnergy,hArea⟩ := hCut j u hu B hBcard hBres
  let S := closure (cuspRegion C.lift.group normInnerCut (C.atlas.generator (C.labels j)))
  have hBall (q : OrbitSurface C.lift.group) (hq : q ∈ S) (y : OrbitSurface C.lift.group)
      (hy : y ∈ ball q R) : f y = 1 :=
    hPlateau y ((infDist_le_dist_of_mem hq).trans (mem_ball.mp hy).le)
  have hFinite := hEnergy.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨hU,hVariance,hContract⟩ := hFHeat C.lift.group f hCont.measurable hRange hL2 hFinite
  obtain ⟨φ,hLip,hF,hOne,hEn,hAf⟩ :=
    hSmooth C.lift.group S f hCont.measurable hRange hBall hU hVariance hContract
  refine ⟨φ,hLip,hF,hOne,?_,?_⟩
  · refine hAf.trans ((mul_le_mul' le_rfl hArea).trans_eq ?_)
    rw [←ENNReal.ofReal_inv_of_pos hα₀,←ENNReal.ofReal_mul (inv_nonneg.mpr hα₀.le),mul_assoc]
  · refine hEn.trans ((mul_le_mul' le_rfl hEnergy).trans_eq ?_)
    rw [←ENNReal.ofReal_mul hd.le]
    congr 1
    ring


section OriginalWP

universe u v w z

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local.Joint WP.V5.Local.BorderedSource
open WP.V5.Spectral.ModifiedArea

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  {A : AmbientRealization H} {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) (T : MulticurveTopology.{u,v,w,z} G H)
  (MI : MirzakhaniIntegration G H T) (Slices : ClassicalBorderedSlices W)

include T MI Slices in
/-- The original N.6 upper bound for the intrinsic failures of the
original N.2 cutoff, on the original WP geometry and with its original
labels. The finite triangulation is chosen pointwise. The probability
integrates the intrinsic physical failures only. -/
theorem wp_original_n1_bad_label_mean
    (hMin : NormalMinimizingSegmentComparison) (hHess : SquaredDistanceHessianComparison)
    (hBow : BowditchClosedSurfaceTriangulation) (hArea : BiLipschitzFaceAreaComparison)
    (hHeat : ClassicalHyperbolicHeatTimeOne)
    (hBishop : ∀ (X : ProperPointedMeasured) (g : SmoothRealization X),
      letI := g.charts
      letI : MetricSpace X := X.metric
      IsConnected (univ : Set X) →
      ∀ K : ℝ, 0 < K → (∀ x : X, -K ≤ gaussianCurvature g.weight x) →
      ∀ (R : ℝ), 0 < R → ∀ x : X,
        X.measure (ball x R) ≤ ENNReal.ofReal (2*Real.pi/K*(Real.cosh (Real.sqrt K*R)-1)))
    (hCap : ClosedPlanarBoundaryCapping)
    (hResistance : PlanarResistanceCountComparison) :
    ∃ (M : NNReal) (u₀ E Q C₀ : ℝ),
      1 < u₀ ∧ 0 < E ∧ 0 ≤ Q ∧ 0 < C₀ ∧
      ∀ (n : ℕ), 3 ≤ n → ∀ (hs : WP.Stable 0 n) (u : ℝ), u₀ ≤ u →
        meanBadLabelFraction (wpProbability G 0 n) n (fun X j =>
          let C := (W.typeData 0 n hs).sourceCusps X
          letI := C.discrete
          letI := C.free
          ¬ HasOriginalCuspCutoff C.lift.group (C.atlas.generator (C.labels j)) M
            (ENNReal.ofReal (Q*u)) (ENNReal.ofReal (E/Real.log u))) ≤
          ENNReal.ofReal (C₀*resistanceFailureRate u) := by
  obtain ⟨a,l,M,D,P,dv,dc,hP,hCutoff⟩ :=
    actual_filled_smoothed_cutoff_from_bowditch hMin hHess hBow hArea hHeat hBishop
  obtain ⟨c,hc,hRate⟩ := hResistance (2*dv)
  obtain ⟨u₀,E,Q,hu₀,hE,hQ,hGeom⟩ := hCutoff c hc
  obtain ⟨C₀,hC₀,hMean⟩ :=
    original_wp_bad_cusp_mean_bound W T MI Slices dc P c hP hc
  refine ⟨M,u₀,E,Q,C₀,hu₀,hE,hQ,hC₀,?_⟩
  intro n hn hs u hu
  let Ω := G.Moduli 0 n (fun _ => 0)
  let C (X : Ω) := (W.typeData 0 n hs).sourceCusps X
  let _ (X : Ω) := (C X).discrete
  let _ (X : Ω) := (C X).free
  let root (X : Ω) : FilledPoint (C X).lift.group :=
    oldPoint (C X).lift.group (OrbitSurface.projection (C X).lift.group UpperHalfPlane.I)
  let S (X : Ω) := sourcePointed (C X) (root X)
  let mesh (X : Ω) : ClosedSurfaceTriangulation (S X) a l D :=
    (hGeom _ _ (C X) (root X)).choose
  have hSpec (X : Ω) := (hGeom _ _ (C X) (root X)).choose_spec
  let V (X : Ω) := (mesh X).Vertex
  let _ (X : Ω) : Fintype (V X) := (mesh X).vertexFinite
  let graph (X : Ω) := triangleOneSkeleton (mesh X).vertices
  let assign (X : Ω) : Fin n → V X := (hSpec X).2.2.choose
  let bad (X : Ω) (j : Fin n) :=
    ¬ HasOriginalCuspCutoff (C X).lift.group ((C X).atlas.generator ((C X).labels j)) M
      (ENNReal.ofReal (Q*u)) (ENNReal.ofReal (E/Real.log u))
  have hFailure (X : Ω) :
      ((resistanceFailureVertices (graph X) c u).card : ℝ≥0∞) ≤
        ENNReal.ofReal (c⁻¹*resistanceFailureRate u)*(Fintype.card (V X) : ℝ≥0∞) := by
    have hS : Nonempty (S X ≃ₜ WP.Topology.StandardOrientable.model 0 0) :=
      wp_filled_sphere hCap W n hs X
    exact hRate (V X) (graph X) (spherical_triangulation_planar (S X) a l D (mesh X) hS) (hSpec X).2.1
      u (hu₀.le.trans hu)
  have hBad (X : Ω) (j : Fin n) (h : bad X j) :
      assign X j ∈ resistanceFailureVertices (graph X) c u := by
    by_contra ha
    exact h ((hSpec X).2.2.choose_spec.2 j u hu ha)
  exact hMean n hn hs u (hu₀.le.trans hu) V graph assign bad
    (fun X => (hSpec X).1) hFailure (fun X => (hSpec X).2.2.choose_spec.1) hBad

end OriginalWP

end WP.V5.CuspOpening
