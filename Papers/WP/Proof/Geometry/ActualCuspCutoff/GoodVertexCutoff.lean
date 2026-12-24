import Papers.WP.Proof.Geometry.ActualCuspCutoff.AffineCutoffTransport

/-! The good-vertex resistance certificate produces the original
pre-smoothing cutoff with the exact logarithmic and linear rates. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Spectral.PlanarCutoffs
open WP.V5.Geometry.ConformalNormal.MetricConstruction
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Spectral.CuspRelative WP.V5.Geometry.ConformalNormal
open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Classical BigOperators

variable {Gamma : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Gamma n)
local instance goodVertexDiscrete : DiscreteTopology C.lift.group := C.discrete
local instance goodVertexFree : IsCancelSMul C.lift.group ℍ := C.free
local instance goodVertexMeas : MeasurableSpace (FilledPoint C.lift.group) := borel _
local instance goodVertexBorel : BorelSpace (FilledPoint C.lift.group) := ⟨rfl⟩

/-- A good vertex in the actual filled triangulation yields the real
pre-smoothing cutoff on the original surface, with logarithmic weak
energy and linear old support area. -/
theorem resistance_good_vertex_original_locally_lipschitz_cutoff_of_log_budget {I V : Type*} [Fintype I] [Fintype V]
    (root : FilledPoint C.lift.group) (G : SimpleGraph V) (ρ : V)
    (verts : I → Fin 3 → V) (m Dvertex Dcusp : ℕ)
    (hE : ∀ i j, triangleEdges (verts i) j ∈ G.edgeFinset)
    (hM : ∀ edge ∈ G.edgeFinset, ((Finset.univ : Finset (I × Fin 3)).filter
      (fun ij => triangleEdges (verts ij.1) ij.2 = edge)).card ≤ 2)
    (hDegree : ∀ v, ((Finset.univ : Finset I).filter (fun i => ∃ j : Fin 3, verts i j = v)).card ≤ Dvertex)
    (e : I → referenceTriangle → FilledPoint C.lift.group)
    (hClosed : ∀ i, IsClosed (range (e i))) (hCover : (⋃ i, range (e i)) = univ)
    (hBary : ∀ i j p q, e i p = e j q → ∀ v,
      faceVertexWeight (verts i) p.val v = faceVertexWeight (verts j) q.val v)
    (A : NNReal)
    (hInv : let X := sourcePointed C root; letI : MetricSpace X := X.metric;
      ∀ i (p q : referenceTriangle),
        ‖Complex.equivRealProdCLM.symm (p.val-q.val)‖ ≤ (A:ℝ)*dist (α:=X) (e i p) (e i q))
    (hSeg : let X := sourcePointed C root; letI : MetricSpace X := X.metric;
      ∀ x y : X, ∃ γ : ℝ → X, Continuous γ ∧ γ 0 = x ∧ γ 1 = y ∧
        ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
          dist (γ s) (γ t) ≤ dist x y*|s-t|)
    (U : I → Set (FilledPoint C.lift.group)) (hU : ∀ i, IsOpen (U i))
    (hSub : ∀ i, U i ⊆ range (e i)) (hAE : ∀ᵐ x ∂areaMeasure (actualWeight C), ∃ i, x ∈ U i)
    (M c : ℝ) (hM₀ : 0 ≤ M) (hc : 0 < c)
    (hArea : ∀ i, areaMeasure (actualWeight C) (range (e i)) ≤ ENNReal.ofReal M)
    (hCusp : ∀ i, (oldSupportCusps C (range (e i))).card ≤ Dcusp)
    (S : Set (OrbitSurface C.lift.group))
    (hPlateau : ∀ q ∈ S, ∃ (i : I) (p : referenceTriangle),
      e i p = oldPoint C.lift.group q ∧ ∀ j : Fin 3, G.edist ρ (verts i j) ≤ m) :
    ∀ (u : ℝ), 0 < Real.log u → 4*(m:ℝ) ≤ c*Real.log u → ∀ B : Finset V,
      (B.card : ℝ) ≤ c⁻¹*u →
      ENNReal.ofReal (c*Real.log u) ≤ effectiveResistance G ρ B →
      ∃ f : OrbitSurface C.lift.group → ℝ, Continuous f ∧
        (∀ q, f q ∈ Icc (0:ℝ) 1) ∧ (∀ q ∈ S, f q = 1) ∧
        MemLp (fun q => (f q:ℂ)) 2 (OrbitSurface.area C.lift.group) ∧
        weakEnergy C.lift.group (fun q => (f q:ℂ)) ≤
          ENNReal.ofReal (((2*(A:ℝ)^2*M/(Real.sqrt 3/4))*(Real.sqrt 3/3)*(4/c))/Real.log u) ∧
        OrbitSurface.area C.lift.group {q | f q ≠ 0} ≤
          ENNReal.ofReal (((Dvertex:ℝ)*(M+Dcusp*capCircumference)/c)*u) ∧
        (∀ p ∈ upperPlane, ∃ U, IsOpen U ∧ p ∈ U ∧ ∃ B : NNReal,
        LipschitzOnWith B (originalRealLift C.lift.group f) U) := by
  intro u hp hBudget B hB hRes
  obtain ⟨h,hUnit,hSupport,hm,hEnergy⟩ :=
    resistance_graph_plateau_of_log_budget m c u hc hp hBudget G ρ B hRes
  obtain ⟨F,hValues,hRange,hF,hLp,hL2,hOld,hLocal⟩ :=
    exists_original_affine_triangle_locally_lipschitz_cutoff C root verts h B hUnit hSupport e hClosed hCover hBary A hInv
      hSeg U hU hSub hAE M hM₀ hArea Dcusp hCusp
  let f : OrbitSurface C.lift.group → ℝ := F ∘ oldPoint C.lift.group
  refine ⟨f,hF,hRange,?_,hLp,?_,?_,hLocal⟩
  · intro q hq
    obtain ⟨i,p,he,hi⟩ := hPlateau q hq
    change F (oldPoint C.lift.group q) = 1
    rw [←he,hValues,hm _ (hi 0),hm _ (hi 1),hm _ (hi 2),affine_triangle_cutoff_constant]
  · apply hL2.trans
    have hAff := (affine_faces_energy_le G verts hE hM h).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hEnergy (by positivity : 0 ≤ Real.sqrt 3/3)))
    apply (mul_le_mul' le_rfl hAff).trans_eq
    rw [←ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  · apply hOld.trans
    have hCount := triangles_meeting_card verts B Dvertex hDegree
    let C₀ := ENNReal.ofReal M + Dcusp*ENNReal.ofReal capCircumference
    calc
      _ ≤ (Dvertex : ℝ≥0∞)*B.card*C₀ := mul_le_mul' (by exact_mod_cast hCount) le_rfl
      _ = ENNReal.ofReal ((Dvertex:ℝ)*(B.card:ℝ)*(M+Dcusp*capCircumference)) := by
        have hA : C₀ = ENNReal.ofReal (M+Dcusp*capCircumference) := by
          rw [ENNReal.ofReal_add hM₀ (mul_nonneg (Nat.cast_nonneg _) capCircumference_pos.le),
            ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
        rw [hA,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast,ENNReal.ofReal_natCast]
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        rw [show (Dvertex:ℝ)*(M+Dcusp*capCircumference)/c*u =
          (Dvertex:ℝ)*(c⁻¹*u)*(M+Dcusp*capCircumference) by ring]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _))
          (add_nonneg hM₀ (mul_nonneg (Nat.cast_nonneg _) capCircumference_pos.le))

/-- A good vertex in the actual filled triangulation yields the real
pre-smoothing cutoff on the original surface, with logarithmic weak
energy and linear old support area. -/
theorem resistance_good_vertex_original_cutoff_of_log_budget {I V : Type*} [Fintype I] [Fintype V]
    (root : FilledPoint C.lift.group) (G : SimpleGraph V) (ρ : V)
    (verts : I → Fin 3 → V) (m Dvertex Dcusp : ℕ)
    (hE : ∀ i j, triangleEdges (verts i) j ∈ G.edgeFinset)
    (hM : ∀ edge ∈ G.edgeFinset, ((Finset.univ : Finset (I × Fin 3)).filter
      (fun ij => triangleEdges (verts ij.1) ij.2 = edge)).card ≤ 2)
    (hDegree : ∀ v, ((Finset.univ : Finset I).filter (fun i => ∃ j : Fin 3, verts i j = v)).card ≤ Dvertex)
    (e : I → referenceTriangle → FilledPoint C.lift.group)
    (hClosed : ∀ i, IsClosed (range (e i))) (hCover : (⋃ i, range (e i)) = univ)
    (hBary : ∀ i j p q, e i p = e j q → ∀ v,
      faceVertexWeight (verts i) p.val v = faceVertexWeight (verts j) q.val v)
    (A : NNReal)
    (hInv : let X := sourcePointed C root; letI : MetricSpace X := X.metric;
      ∀ i (p q : referenceTriangle),
        ‖Complex.equivRealProdCLM.symm (p.val-q.val)‖ ≤ (A:ℝ)*dist (α:=X) (e i p) (e i q))
    (hSeg : let X := sourcePointed C root; letI : MetricSpace X := X.metric;
      ∀ x y : X, ∃ γ : ℝ → X, Continuous γ ∧ γ 0 = x ∧ γ 1 = y ∧
        ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
          dist (γ s) (γ t) ≤ dist x y*|s-t|)
    (U : I → Set (FilledPoint C.lift.group)) (hU : ∀ i, IsOpen (U i))
    (hSub : ∀ i, U i ⊆ range (e i)) (hAE : ∀ᵐ x ∂areaMeasure (actualWeight C), ∃ i, x ∈ U i)
    (M c : ℝ) (hM₀ : 0 ≤ M) (hc : 0 < c)
    (hArea : ∀ i, areaMeasure (actualWeight C) (range (e i)) ≤ ENNReal.ofReal M)
    (hCusp : ∀ i, (oldSupportCusps C (range (e i))).card ≤ Dcusp)
    (S : Set (OrbitSurface C.lift.group))
    (hPlateau : ∀ q ∈ S, ∃ (i : I) (p : referenceTriangle),
      e i p = oldPoint C.lift.group q ∧ ∀ j : Fin 3, G.edist ρ (verts i j) ≤ m) :
    ∀ (u : ℝ), 0 < Real.log u → 4*(m:ℝ) ≤ c*Real.log u → ∀ B : Finset V,
      (B.card : ℝ) ≤ c⁻¹*u →
      ENNReal.ofReal (c*Real.log u) ≤ effectiveResistance G ρ B →
      ∃ f : OrbitSurface C.lift.group → ℝ, Continuous f ∧
        (∀ q, f q ∈ Icc (0:ℝ) 1) ∧ (∀ q ∈ S, f q = 1) ∧
        MemLp (fun q => (f q:ℂ)) 2 (OrbitSurface.area C.lift.group) ∧
        weakEnergy C.lift.group (fun q => (f q:ℂ)) ≤
          ENNReal.ofReal (((2*(A:ℝ)^2*M/(Real.sqrt 3/4))*(Real.sqrt 3/3)*(4/c))/Real.log u) ∧
        OrbitSurface.area C.lift.group {q | f q ≠ 0} ≤
          ENNReal.ofReal (((Dvertex:ℝ)*(M+Dcusp*capCircumference)/c)*u) := by
  intro u hp hBudget B hB hRes
  obtain ⟨f,hF,hRange,hOne,hLp,hEnergy,hAreaOld,_hLocal⟩ :=
    resistance_good_vertex_original_locally_lipschitz_cutoff_of_log_budget C root G ρ
      verts m Dvertex Dcusp hE hM hDegree e hClosed hCover hBary A hInv hSeg U hU hSub hAE
      M c hM₀ hc hArea hCusp S hPlateau u hp hBudget B hB hRes
  exact ⟨f,hF,hRange,hOne,hLp,hEnergy,hAreaOld⟩

/-- The original pre-smoothing cutoff with its graph-independent threshold. -/
theorem resistance_good_vertex_original_cutoff {I V : Type*} [Fintype I] [Fintype V]
    (root : FilledPoint C.lift.group) (G : SimpleGraph V) (ρ : V)
    (verts : I → Fin 3 → V) (m Dvertex Dcusp : ℕ)
    (hE : ∀ i j, triangleEdges (verts i) j ∈ G.edgeFinset)
    (hM : ∀ edge ∈ G.edgeFinset, ((Finset.univ : Finset (I × Fin 3)).filter
      (fun ij => triangleEdges (verts ij.1) ij.2 = edge)).card ≤ 2)
    (hDegree : ∀ v, ((Finset.univ : Finset I).filter (fun i => ∃ j : Fin 3, verts i j = v)).card ≤ Dvertex)
    (e : I → referenceTriangle → FilledPoint C.lift.group)
    (hClosed : ∀ i, IsClosed (range (e i))) (hCover : (⋃ i, range (e i)) = univ)
    (hBary : ∀ i j p q, e i p = e j q → ∀ v,
      faceVertexWeight (verts i) p.val v = faceVertexWeight (verts j) q.val v)
    (A : NNReal)
    (hInv : let X := sourcePointed C root; letI : MetricSpace X := X.metric;
      ∀ i (p q : referenceTriangle),
        ‖Complex.equivRealProdCLM.symm (p.val-q.val)‖ ≤ (A:ℝ)*dist (α:=X) (e i p) (e i q))
    (hSeg : let X := sourcePointed C root; letI : MetricSpace X := X.metric;
      ∀ x y : X, ∃ γ : ℝ → X, Continuous γ ∧ γ 0 = x ∧ γ 1 = y ∧
        ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
          dist (γ s) (γ t) ≤ dist x y*|s-t|)
    (U : I → Set (FilledPoint C.lift.group)) (hU : ∀ i, IsOpen (U i))
    (hSub : ∀ i, U i ⊆ range (e i)) (hAE : ∀ᵐ x ∂areaMeasure (actualWeight C), ∃ i, x ∈ U i)
    (M c : ℝ) (hM₀ : 0 ≤ M) (hc : 0 < c)
    (hArea : ∀ i, areaMeasure (actualWeight C) (range (e i)) ≤ ENNReal.ofReal M)
    (hCusp : ∀ i, (oldSupportCusps C (range (e i))).card ≤ Dcusp)
    (S : Set (OrbitSurface C.lift.group))
    (hPlateau : ∀ q ∈ S, ∃ (i : I) (p : referenceTriangle),
      e i p = oldPoint C.lift.group q ∧ ∀ j : Fin 3, G.edist ρ (verts i j) ≤ m) :
    ∃ u₀ : ℝ, 1 < u₀ ∧ ∀ u ≥ u₀, ∀ B : Finset V,
      (B.card : ℝ) ≤ c⁻¹*u →
      ENNReal.ofReal (c*Real.log u) ≤ effectiveResistance G ρ B →
      ∃ f : OrbitSurface C.lift.group → ℝ, Continuous f ∧
        (∀ q, f q ∈ Icc (0:ℝ) 1) ∧ (∀ q ∈ S, f q = 1) ∧
        MemLp (fun q => (f q:ℂ)) 2 (OrbitSurface.area C.lift.group) ∧
        weakEnergy C.lift.group (fun q => (f q:ℂ)) ≤
          ENNReal.ofReal (((2*(A:ℝ)^2*M/(Real.sqrt 3/4))*(Real.sqrt 3/3)*(4/c))/Real.log u) ∧
        OrbitSurface.area C.lift.group {q | f q ≠ 0} ≤
          ENNReal.ofReal (((Dvertex:ℝ)*(M+Dcusp*capCircumference)/c)*u) := by
  let z : ℝ := 4*(m:ℝ)/c+1
  have hz : 0 < z := by dsimp [z]; positivity
  refine ⟨Real.exp z,Real.one_lt_exp_iff.mpr hz,?_⟩
  intro u hu B hB hRes
  have hLog := Real.log_le_log (Real.exp_pos z) hu
  rw [Real.log_exp] at hLog
  have hBudget : 4*(m:ℝ) ≤ c * Real.log u := by
    have hh : 4*(m:ℝ)/c ≤ Real.log u := by dsimp only [z] at hLog; linarith
    exact (div_le_iff₀ hc).mp hh |>.trans_eq (mul_comm _ _)
  exact resistance_good_vertex_original_cutoff_of_log_budget C root G ρ verts m Dvertex Dcusp
    hE hM hDegree e hClosed hCover hBary A hInv hSeg U hU hSub hAE M c hM₀ hc hArea hCusp
    S hPlateau u (hz.trans_le hLog) hBudget B hB hRes

/-- Construct the metric dictionary used by the two segment hypotheses. -/
theorem resistance_good_vertex_original_locally_lipschitz_cutoff_of_log_budget_with_metric_dictionary {I V : Type*} [Fintype I] [Fintype V]
    (root : FilledPoint C.lift.group) (G : SimpleGraph V) (ρ : V)
    (verts : I → Fin 3 → V) (m Dvertex Dcusp : ℕ)
    (hE : ∀ i j, triangleEdges (verts i) j ∈ G.edgeFinset)
    (hM : ∀ edge ∈ G.edgeFinset, ((Finset.univ : Finset (I × Fin 3)).filter
      (fun ij => triangleEdges (verts ij.1) ij.2 = edge)).card ≤ 2)
    (hDegree : ∀ v, ((Finset.univ : Finset I).filter (fun i => ∃ j : Fin 3, verts i j = v)).card ≤ Dvertex)
    (e : I → referenceTriangle → FilledPoint C.lift.group)
    (hClosed : ∀ i, IsClosed (range (e i))) (hCover : (⋃ i, range (e i)) = univ)
    (hBary : ∀ i j p q, e i p = e j q → ∀ v,
      faceVertexWeight (verts i) p.val v = faceVertexWeight (verts j) q.val v)
    (A : NNReal) :
    ∃ h : SmoothCompactMetricTarget,
    ∀ (hInv : let X := actualPointed C h root; letI : MetricSpace X := X.metric;
      ∀ i (p q : referenceTriangle),
        ‖Complex.equivRealProdCLM.symm (p.val-q.val)‖ ≤ (A:ℝ)*dist (α:=X) (e i p) (e i q))
    (hSeg : let X := actualPointed C h root; letI : MetricSpace X := X.metric;
      ∀ x y : X, ∃ γ : ℝ → X, Continuous γ ∧ γ 0 = x ∧ γ 1 = y ∧
        ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
          dist (γ s) (γ t) ≤ dist x y*|s-t|)
    (U : I → Set (FilledPoint C.lift.group)) (hU : ∀ i, IsOpen (U i))
    (hSub : ∀ i, U i ⊆ range (e i)) (hAE : ∀ᵐ x ∂areaMeasure (actualWeight C), ∃ i, x ∈ U i)
    (M c : ℝ) (hM₀ : 0 ≤ M) (hc : 0 < c)
    (hArea : ∀ i, areaMeasure (actualWeight C) (range (e i)) ≤ ENNReal.ofReal M)
    (hCusp : ∀ i, (oldSupportCusps C (range (e i))).card ≤ Dcusp)
    (S : Set (OrbitSurface C.lift.group))
    (hPlateau : ∀ q ∈ S, ∃ (i : I) (p : referenceTriangle),
      e i p = oldPoint C.lift.group q ∧ ∀ j : Fin 3, G.edist ρ (verts i j) ≤ m),
    ∀ (u : ℝ), 0 < Real.log u → 4*(m:ℝ) ≤ c*Real.log u → ∀ B : Finset V,
      (B.card : ℝ) ≤ c⁻¹*u →
      ENNReal.ofReal (c*Real.log u) ≤ effectiveResistance G ρ B →
      ∃ f : OrbitSurface C.lift.group → ℝ, Continuous f ∧
        (∀ q, f q ∈ Icc (0:ℝ) 1) ∧ (∀ q ∈ S, f q = 1) ∧
        MemLp (fun q => (f q:ℂ)) 2 (OrbitSurface.area C.lift.group) ∧
        weakEnergy C.lift.group (fun q => (f q:ℂ)) ≤
          ENNReal.ofReal (((2*(A:ℝ)^2*M/(Real.sqrt 3/4))*(Real.sqrt 3/3)*(4/c))/Real.log u) ∧
        OrbitSurface.area C.lift.group {q | f q ≠ 0} ≤
          ENNReal.ofReal (((Dvertex:ℝ)*(M+Dcusp*capCircumference)/c)*u) ∧
        (∀ p ∈ upperPlane, ∃ U, IsOpen U ∧ p ∈ U ∧ ∃ B : NNReal,
        LipschitzOnWith B (originalRealLift C.lift.group f) U) := by
  refine ⟨Classical.smooth_compact_metric_dictionary, ?_⟩
  intro hInv hSeg U hU hSub hAE M c hM₀ hc hArea hCusp S hPlateau
  exact resistance_good_vertex_original_locally_lipschitz_cutoff_of_log_budget C root G ρ
    verts m Dvertex Dcusp hE hM hDegree e hClosed hCover hBary A hInv hSeg
    U hU hSub hAE M c hM₀ hc hArea hCusp S hPlateau

end WP.V5.Spectral.PlanarCutoffs
