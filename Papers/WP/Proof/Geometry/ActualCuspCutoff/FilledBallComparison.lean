import Papers.WP.Proof.Geometry.ActualCuspCutoff.ClosedCuspPackingData
import Papers.WP.Proof.Geometry.ActualModifiedLocalModels.GlobalCurvature

/-! Ball area for the exact filled metric used in N.3, applying the
ordinary two-dimensional Bishop comparison to the source curvature
bound from (N.4). -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Classical

namespace WP.V5.Spectral.PlanarCutoffs

open WP.Geometry.HyperbolicModel
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.SourceCuspFilling WP.V5.Spectral.CuspRelative
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Spectral.ModifiedLocalModels WP.V5.Spectral.ModifiedArea
open WP.V5.Geometry.ConformalNormal WP.V5.MeasuredGeometry

variable
    (hBishop : ∀ (X : ProperPointedMeasured) (g : SmoothRealization X),
      letI := g.charts
      letI : MetricSpace X := X.metric
      IsConnected (univ : Set X) →
      ∀ K : ℝ, 0 < K → (∀ x : X, -K ≤ gaussianCurvature g.weight x) →
      ∀ (R : ℝ), 0 < R → ∀ x : X,
        X.measure (ball x R) ≤ ENNReal.ofReal (2*Real.pi/K*(Real.cosh (Real.sqrt K*R)-1)))

include hBishop

/-- Specialization of the classical two-dimensional comparison to the
actual smooth filled normal geometry. The reference metric, computed
curvature and original modified area all use the same weight. -/
theorem actual_filled_ball_area_comparison
:
    ∃ K : ℝ, 0 < K ∧ ∀ (Γ : SurfaceGroup) (n : ℕ) (C : LabelledCuspGeometry Γ n),
      letI := C.discrete
      letI := C.free
      letI : MeasurableSpace (FilledPoint C.lift.group) := borel _
      ∀ (root : FilledPoint C.lift.group),
        let X := sourcePointed C root
        letI : MetricSpace X := X.metric
        ∀ (R : ℝ), 0 < R → ∀ x : X,
          areaMeasure (actualWeight C) (ball x R) ≤
            ENNReal.ofReal (2*Real.pi/K*(Real.cosh (Real.sqrt K*R)-1)) := by
  obtain ⟨K,hK,hCurv⟩ := actual_filled_gaussian_curvature_uniform
  refine ⟨K,hK,?_⟩
  intro Γ n C
  let := C.discrete
  let := C.free
  let : MeasurableSpace (FilledPoint C.lift.group) := borel _
  intro root
  let X := sourcePointed C root
  let : MetricSpace X := X.metric
  let g := sourceGeometry C root
  have hConn : IsConnected (univ : Set X) := by
    change IsConnected (univ : Set (FilledPoint C.lift.group))
    exact isConnected_univ
  have hLow (x : X) : -K ≤ gaussianCurvature (actualWeight C) x :=
    (abs_le.mp (hCurv Γ n C x)).1
  dsimp only
  intro R hR x
  exact hBishop X g hConn K hK hLow R hR x

/-- Use the actual curvature bound to fix the integer ball budget in
the graph-radius argument for every old sample and every actual cusp. -/
theorem actual_filled_ball_graph_budget
    (R a : ℝ) (hR : 0 < R) (ha : 0 < a) :
    ∃ m : ℕ, ∀ (Γ : SurfaceGroup) (n : ℕ) (C : LabelledCuspGeometry Γ n),
      letI := C.discrete
      letI := C.free
      letI : MeasurableSpace (FilledPoint C.lift.group) := borel _
      ∀ (root : FilledPoint C.lift.group),
        let X := sourcePointed C root
        letI : MetricSpace X := X.metric
        ∀ x : X, areaMeasure (actualWeight C) (ball x R) ≤ (m : ℝ≥0∞)*ENNReal.ofReal a := by
  obtain ⟨K,hK,hBall⟩ := actual_filled_ball_area_comparison hBishop
  let b := 2*Real.pi/K*(Real.cosh (Real.sqrt K*R)-1)
  let m := ⌈b/a⌉₊
  refine ⟨m,?_⟩
  intro Γ n C root
  dsimp only
  intro x
  have hle : b ≤ (m:ℝ)*a := (div_le_iff₀ ha).mp (Nat.le_ceil _)
  have hB := hBall Γ n C root R hR x
  change _ ≤ ENNReal.ofReal b at hB
  exact hB.trans ((ENNReal.ofReal_le_ofReal hle).trans_eq
    (by rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]))


/-- On any triangulation of the exact filled surface satisfying the
ordinary face diameter and area conditions, the physical cusp assignment
and incidence bound come from the very same ball-area comparison. -/
theorem actual_filled_triangle_and_cusp_packing.{u} (D a : ℝ) (hD : 0 ≤ D) (ha : 0 < a) :
    ∃ d k : ℕ, ∀ (Γ : SurfaceGroup) (n : ℕ) (C : LabelledCuspGeometry Γ n),
      letI := C.discrete
      letI := C.free
      letI : MeasurableSpace (FilledPoint C.lift.group) := borel _
      ∀ (root : FilledPoint C.lift.group),
        let X := sourcePointed C root
        letI : MetricSpace X := X.metric
        ∀ {I V : Type u} [Fintype I] [Fintype V] (G : SimpleGraph V) (verts : I → Fin 3 → V)
        (vertex : V → X) (face cell : I → Set X),
        (∀ i j, vertex (verts i j) ∈ face i) →
        (∀ p : X, ∃ i, p ∈ face i) →
        (∀ i, cell i ⊆ face i) →
        (∀ i, MeasurableSet (cell i)) →
        Pairwise (fun i j => Disjoint (cell i) (cell j)) →
        (∀ i, ENNReal.ofReal a ≤ areaMeasure (actualWeight C) (cell i)) →
        (∀ i p q, p ∈ face i → q ∈ face i → dist p q ≤ D) →
        (∀ v w, G.Adj v w → ∃ i j l, verts i j = v ∧ verts i l = w) →
        (∀ v, ∃ i j, verts i j = v) →
        (∀ v, ((Finset.univ : Finset I).filter (fun i => ∃ j, verts i j = v)).card ≤ d) ∧
        (∀ v, G.degree v ≤ 2*d) ∧
        (Fintype.card V : ℝ≥0∞) ≤ ENNReal.ofReal (3/a) * (areaMeasure (actualWeight C)) univ ∧
        (∀ i, (oldSupportCusps C (face i)).card ≤ k) ∧
        ∃ atFace : Fin C.atlas.count → I,
          (∀ j, newPoint C.lift.group (sourceCuspEquiv C j) ∈ face (atFace j)) ∧
          ∀ v, ((Finset.univ : Finset (Fin C.atlas.count)).filter
            (fun j => verts (atFace j) 0 = v)).card ≤ k := by
  obtain ⟨K,hK,hBall⟩ := actual_filled_ball_area_comparison hBishop
  obtain ⟨r,hr,hCusp⟩ := actual_n1_closed_cusp_packing
  let R := D+2*r+1
  let b := 2*Real.pi/K*(Real.cosh (Real.sqrt K*R)-1)
  have hb : 0 ≤ b := mul_nonneg (by positivity) (sub_nonneg.mpr (Real.one_le_cosh _))
  have hR : 0 < R := by dsimp [R]; linarith
  have hRadius : D+1 ≤ R := by dsimp [R]; linarith
  refine ⟨⌈b/a⌉₊,⌈b/capLowerMass⌉₊,?_⟩
  intro Γ n C
  let := C.discrete
  let := C.free
  let : MeasurableSpace (FilledPoint C.lift.group) := borel _
  intro root
  let X := sourcePointed C root
  let : MetricSpace X := X.metric
  dsimp only
  intro I V hI hV G verts vertex face cell hVert hCover hSub hMeas hDis hMass hDiam hEdge hVcover
  let vertSet (i : I) := Finset.univ.image (verts i)
  have hThree (i : I) : (vertSet i).card ≤ 3 :=
    (Finset.card_image_le).trans (by simp)
  have hVerts : ∀ i v, v ∈ vertSet i ↔ ∃ j, verts i j = v := by
    intro i v
    simp [vertSet]
  have hBall' (x : X) : areaMeasure (actualWeight C) (ball x R) ≤ ENNReal.ofReal b :=
    hBall Γ n C root R hR x
  have hBox (x : X) : areaMeasure (actualWeight C) (ball x (D+1)) ≤ ENNReal.ofReal b :=
    (measure_mono (ball_subset_ball hRadius)).trans (hBall' x)
  have hFaces := packed_filled_triangle_incidence (areaMeasure (actualWeight C)) G vertSet vertex
    face cell (D+1) a b ha hb hBox hThree
    (fun v w h => by
      obtain ⟨i,j,k,hj,hk⟩ := hEdge v w h
      exact ⟨i,(hVerts i v).mpr ⟨j,hj⟩,(hVerts i w).mpr ⟨k,hk⟩⟩)
    hMeas hDis hMass (fun i v hv => by
      obtain ⟨j,rfl⟩ := (hVerts i v).mp hv
      exact ⟨hSub i,fun p hp => mem_ball.mpr ((hDiam i p (vertex (verts i j)) hp
        (hVert i j)).trans_lt (by linarith))⟩)
  have hSize := vertex_card_le_triangle_area (areaMeasure (actualWeight C)) cell vertSet a ha
    hMeas hDis hMass (fun v => by
      obtain ⟨i,j,hj⟩ := hVcover v
      exact ⟨i,(hVerts i v).mpr ⟨j,hj⟩⟩) hThree
  choose atFace hAt using fun j : Fin C.atlas.count =>
      hCover (newPoint C.lift.group (sourceCuspEquiv C j))
  let anchor (i : I) := vertex (verts i 0)
  let assign (j : Fin C.atlas.count) := verts (atFace j) 0
  have hCusp' := hCusp Γ n C root assign vertex anchor face D b hb hBall'
    (fun j => hDiam _ _ _ (hAt j) (hVert _ 0))
    (fun i p hp => hDiam _ _ _ hp (hVert i 0))
  refine ⟨?_,hFaces.2,hSize,hCusp'.2,atFace,hAt,hCusp'.1⟩
  intro v
  simpa only [hVerts] using hFaces.1 v

end WP.V5.Spectral.PlanarCutoffs
