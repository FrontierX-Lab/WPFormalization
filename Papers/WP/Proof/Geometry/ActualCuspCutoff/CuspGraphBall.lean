import Papers.WP.Proof.Geometry.ActualCuspCutoff.TriangleBallPacking
import Papers.WP.Proof.Geometry.ActualCuspCutoff.NeighborhoodDisk

/-! The fixed graph ball contains all vertices of every triangle
through the required OLD neighborhood of the genuine target cusp. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Spectral.PlanarCutoffs
open WP.V5.Geometry.ConformalNormal.MetricConstruction
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Geometry.ConformalNormal
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Spectral.CuspAngularNorm WP.V5.Spectral.SourceCuspFilling
open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

/-- The full new ball and the old cusp neighborhood use the metric of the constructed dictionary. -/
abbrev FilledCuspFullGraphBallConclusion (h : SmoothCompactMetricTarget) (R : ℝ) : Prop :=
    ∃ Rstar : ℝ, 0 < Rstar ∧ ∀ {Gamma : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Gamma n),
      letI := C.discrete
      letI := C.free
      letI : MeasurableSpace (FilledPoint C.lift.group) := borel _
      ∀ (j : Fin C.atlas.count),
        let o := newPoint C.lift.group (sourceCuspEquiv C j)
        let X := actualPointed C h o
        letI : MetricSpace X := X.metric
        ∀ {V I : Type*} [Fintype I] (G : SimpleGraph V)
        (face cell : I → Set X) (verts : I → Fin 3 → V),
        (∀ i, IsClosed (face i)) → (∀ i a b, a ≠ b → G.Adj (verts i a) (verts i b)) →
        (∀ i k, (face i ∩ face k).Nonempty → ∃ a b, verts i a = verts k b) →
        (∀ i, cell i ⊆ face i) → (∀ i, MeasurableSet (cell i)) →
        Pairwise (fun i k => Disjoint (cell i) (cell k)) →
        (∀ y : X, y ∈ ⋃ i, face i) →
        (∀ x y : X, ∃ γ : ℝ → X, Continuous γ ∧ γ 0 = x ∧ γ 1 = y ∧
          ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, dist (γ s) (γ t) ≤ dist x y*|s-t|) →
        ∀ (a D : ℝ), 0 < a → (∀ i, ENNReal.ofReal a ≤ areaMeasure (actualWeight C) (cell i)) →
        (∀ i, ∀ p ∈ face i, ∀ q ∈ face i, dist p q ≤ D) →
        ∀ (m : ℕ), areaMeasure (actualWeight C) (ball (α:=X) o (Rstar+D)) ≤ (m:ℝ≥0∞)*ENNReal.ofReal a →
        ∀ (i₀ : I), o ∈ face i₀ → ∀ (j₀ : Fin 3),
          (∀ q : OrbitSurface C.lift.group,
            infDist q (closure (cuspRegion C.lift.group normInnerCut (C.atlas.generator j))) ≤ R →
            oldPoint C.lift.group q ∈ ball (α := X) o Rstar) ∧
          ∀ i, (ball (α := X) o Rstar ∩ face i).Nonempty →
            ∀ k : Fin 3, G.edist (verts i₀ j₀) (verts i k) ≤ (3*m:ℕ)

/-- The filled old neighborhood lies in a fixed ball. All vertices of
all faces meeting the full new ball, including points outside the image
of that neighborhood, lie in the stated graph ball. -/
theorem filled_cusp_full_graph_ball (R : ℝ) (hR : 0 ≤ R) :
    FilledCuspFullGraphBallConclusion Classical.smooth_compact_metric_dictionary R := by
  obtain ⟨Rstar,hstar,hDist⟩ := actual_filled_old_neighborhood_radius R hR
  refine ⟨Rstar,hstar,?_⟩
  intro Gamma n C
  let := C.discrete
  let := C.free
  let : MeasurableSpace (FilledPoint C.lift.group) := borel _
  dsimp only
  intro j
  let o := newPoint C.lift.group (sourceCuspEquiv C j)
  let X := sourcePointed C o
  let M := sourceGeometry C o
  let : MetricSpace X := X.metric
  intro V I FI G face cell verts hClosed hAdj hMeet hCell hMeas hDis hCover hSegment
    a D ha hArea hDiam m hBall i₀ ho j₀
  constructor
  · intro q hq
    let y := oldPoint C.lift.group q
    have h := hDist Gamma n C j y (Or.inl ⟨q,hq,rfl⟩)
    rw [←M.metric_eq] at h
    exact mem_ball.mpr (by rw [dist_comm]; exact (ENNReal.ofReal_lt_ofReal_iff hstar).mp h)
  intro i ⟨y,hyBall,hi⟩ k
  have hy : dist (α:=X) o y < Rstar := by
    rw [dist_comm]
    exact mem_ball.mp hyBall
  obtain ⟨γ,hγ,h0,h1,hLip⟩ := hSegment o y
  let S := γ '' Icc (0:ℝ) 1
  have hS : IsPreconnected S := isPreconnected_Icc.image _ hγ.continuousOn
  have hSub : S ⊆ ball (α:=X) o Rstar := by
    rintro _ ⟨t,ht,rfl⟩
    have h := hLip t ht 0 (by simp)
    rw [h0,sub_zero,abs_of_nonneg ht.1] at h
    exact (h.trans (mul_le_of_le_one_right dist_nonneg ht.2)).trans_lt hy
  have ho' : (S ∩ face i₀).Nonempty := ⟨o,⟨0,by simp,h0⟩,ho⟩
  have hi' : (S ∩ face i).Nonempty := ⟨y,⟨1,by simp,h1⟩,hi⟩
  exact graph_radius_of_geometric_face_packing G face cell verts hClosed hAdj hMeet hCell hMeas hDis
    (areaMeasure (actualWeight C)) a D ha hArea hDiam o Rstar m hBall S hS (fun x _ => hCover x)
    hSub i₀ ho' j₀ i hi' k

/-- The graph-radius bound uses the metric of the constructed dictionary. -/
abbrev FilledCuspGraphBallConclusion (h : SmoothCompactMetricTarget) (R : ℝ) : Prop :=
    ∃ Rstar : ℝ, 0 < Rstar ∧ ∀ {Gamma : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Gamma n),
      letI := C.discrete
      letI := C.free
      letI : MeasurableSpace (FilledPoint C.lift.group) := borel _
      ∀ (j : Fin C.atlas.count),
        let o := newPoint C.lift.group (sourceCuspEquiv C j)
        let X := actualPointed C h o
        letI : MetricSpace X := X.metric
        ∀ {V I : Type*} [Fintype I] (G : SimpleGraph V)
        (face cell : I → Set X) (verts : I → Fin 3 → V),
        (∀ i, IsClosed (face i)) → (∀ i a b, a ≠ b → G.Adj (verts i a) (verts i b)) →
        (∀ i k, (face i ∩ face k).Nonempty → ∃ a b, verts i a = verts k b) →
        (∀ i, cell i ⊆ face i) → (∀ i, MeasurableSet (cell i)) →
        Pairwise (fun i k => Disjoint (cell i) (cell k)) →
        (∀ y : X, y ∈ ⋃ i, face i) →
        (∀ x y : X, ∃ γ : ℝ → X, Continuous γ ∧ γ 0 = x ∧ γ 1 = y ∧
          ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, dist (γ s) (γ t) ≤ dist x y*|s-t|) →
        ∀ (a D : ℝ), 0 < a → (∀ i, ENNReal.ofReal a ≤ areaMeasure (actualWeight C) (cell i)) →
        (∀ i, ∀ p ∈ face i, ∀ q ∈ face i, dist p q ≤ D) →
        ∀ (m : ℕ), areaMeasure (actualWeight C) (ball (α:=X) o (Rstar+D)) ≤ (m:ℝ≥0∞)*ENNReal.ofReal a →
        ∀ (i₀ : I), o ∈ face i₀ → ∀ (j₀ : Fin 3) (q : OrbitSurface C.lift.group),
        infDist q (closure (cuspRegion C.lift.group normInnerCut (C.atlas.generator j))) ≤ R →
        ∀ i, oldPoint C.lift.group q ∈ face i → ∀ k : Fin 3, G.edist (verts i₀ j₀) (verts i k) ≤ (3*m:ℕ)

/-- The whole fixed-radius OLD cusp neighborhood is covered by faces whose
vertices lie in one fixed graph ball around the assigned vertex. The face
size is supplied as the usual bounded-geometry packing hypotheses. -/
theorem filled_cusp_graph_ball (R : ℝ) (hR : 0 ≤ R) :
    FilledCuspGraphBallConclusion Classical.smooth_compact_metric_dictionary R := by
  obtain ⟨Rstar,hstar,hFull⟩ := filled_cusp_full_graph_ball R hR
  refine ⟨Rstar,hstar,?_⟩
  intro Gamma n C
  let := C.discrete
  let := C.free
  let : MeasurableSpace (FilledPoint C.lift.group) := borel _
  dsimp only
  intro j V I FI G face cell verts hClosed hAdj hMeet hCell hMeas hDis hCover hSegment
    a D ha hArea hDiam m hBall i₀ ho j₀ q hq i hi k
  obtain ⟨hNear,hGraph⟩ := hFull C j G face cell verts hClosed hAdj hMeet hCell hMeas
    hDis hCover hSegment a D ha hArea hDiam m hBall i₀ ho j₀
  exact hGraph i ⟨oldPoint C.lift.group q,hNear q hq,hi⟩ k

/-- Construct the smooth compact dictionary used by the original conclusion. -/
theorem filled_cusp_full_graph_ball_with_metric_dictionary (R : ℝ) (hR : 0 ≤ R) :
    ∃ h : SmoothCompactMetricTarget, FilledCuspFullGraphBallConclusion h R :=
  ⟨Classical.smooth_compact_metric_dictionary, filled_cusp_full_graph_ball R hR⟩

/-- Construct the smooth compact dictionary used by the original conclusion. -/
theorem filled_cusp_graph_ball_with_metric_dictionary (R : ℝ) (hR : 0 ≤ R) :
    ∃ h : SmoothCompactMetricTarget, FilledCuspGraphBallConclusion h R :=
  ⟨Classical.smooth_compact_metric_dictionary, filled_cusp_graph_ball R hR⟩

end WP.V5.Spectral.PlanarCutoffs
