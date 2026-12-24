import Papers.WP.Proof.Geometry.ActualCuspCutoff.AffineFaceGluing
import Papers.WP.Proof.Geometry.ActualCuspCutoff.FilledFaceEnergy
import Papers.WP.Proof.Geometry.ActualCuspCutoff.OldSupportArea

/-! Transport the reference affine cutoff through the actual original
filled triangulation and back to the old quotient. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Spectral.PlanarCutoffs
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel
open WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Spectral.ModifiedArea WP.V5.Spectral.CuspRelative
open WP.V5.Spectral.ShortCollarSelection
open WP.V5.Geometry.ConformalNormal
open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Classical BigOperators

variable {Gamma : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Gamma n)
local instance affineCutoffDiscrete : DiscreteTopology C.lift.group := C.discrete
local instance affineCutoffFree : IsCancelSMul C.lift.group ℍ := C.free
local instance affineCutoffMeas : MeasurableSpace (FilledPoint C.lift.group) := borel _
local instance affineCutoffBorel : BorelSpace (FilledPoint C.lift.group) := ⟨rfl⟩

/-- The original reference-triangle energy is exactly the finite sum
of its native affine slope times its Euclidean area. -/
theorem referenceFaceEnergy_eq_sum_slopes {V I : Type*} [Fintype I]
    (verts : I → Fin 3 → V) (h : V → ℝ) :
    referenceFaceEnergy verts h =
      ∑ i : I, ENNReal.ofReal (affineTriangleSlopeSq (h (verts i 0)) (h (verts i 1)) (h (verts i 2))) *
        ENNReal.ofReal (Real.sqrt 3/4) := by
  unfold referenceFaceEnergy affineTriangleSlopeSq
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [(affine_triangle_cutoff_gradient _ _ _ _).1,(affine_triangle_cutoff_gradient _ _ _ _).2]
  rw [setLIntegral_const,reference_triangle_area]

/-- The actual triangulation yields an actual weak-energy cutoff on
the unchanged old surface, with the exact reference affine values and
the original support obtained from those SAME faces. -/
theorem exists_original_affine_triangle_locally_lipschitz_cutoff {I V : Type*} [Fintype I] [Fintype V]
    (root : FilledPoint C.lift.group) (verts : I → Fin 3 → V) (h : V → ℝ) (B : Finset V)
    (hUnit : ∀ v, h v ∈ Icc (0:ℝ) 1) (hSupp : ∀ v ∉ B, h v = 0)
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
    (M : ℝ) (hM : 0 ≤ M) (hArea : ∀ i, areaMeasure (actualWeight C) (range (e i)) ≤ ENNReal.ofReal M)
    (D : ℕ) (hD : ∀ i, (oldSupportCusps C (range (e i))).card ≤ D) :
    ∃ F : FilledPoint C.lift.group → ℝ, let u : OrbitSurface C.lift.group → ℝ := F ∘ oldPoint C.lift.group
      (∀ i p, F (e i p) = affineTriangleCutoff (h (verts i 0)) (h (verts i 1)) (h (verts i 2)) p.val) ∧
      (∀ q, u q ∈ Icc (0:ℝ) 1) ∧ Continuous u ∧ (MemLp (fun q => (u q : ℂ)) 2 (OrbitSurface.area C.lift.group)) ∧
      weakEnergy C.lift.group (fun q => (u q : ℂ)) ≤
        ENNReal.ofReal (2*(A:ℝ)^2*M/(Real.sqrt 3/4)) * referenceFaceEnergy verts h ∧
      OrbitSurface.area C.lift.group {q | u q ≠ 0} ≤
        (trianglesMeeting verts B).card * (ENNReal.ofReal M + D*ENNReal.ofReal capCircumference) ∧
      (∀ p ∈ upperPlane, ∃ U, IsOpen U ∧ p ∈ U ∧ ∃ B : NNReal,
        LipschitzOnWith B (originalRealLift C.lift.group u) U) := by
  let X := sourcePointed C root
  let : MetricSpace X := X.metric
  obtain ⟨F,hF,hFace⟩ := exists_glued_affine_face_interpolant (X:=X) e verts h hCover hBary A hInv
  let u : OrbitSurface C.lift.group → ℝ := F ∘ oldPoint C.lift.group
  let s (i : I) := affineTriangleSlopeSq (h (verts i 0)) (h (verts i 1)) (h (verts i 2))
  let K (i : I) := A*(Real.sqrt (s i)).toNNReal
  let L := Finset.univ.sup K
  have hL (i : I) : LipschitzOnWith L F (range (e i)) :=
    (hFace i).weaken (Finset.le_sup (f:=K) (Finset.mem_univ i))
  have hGlobal := lipschitz_of_finite_closed_geodesic_cover (X:=X)
    (fun i => range (e i)) hClosed hCover F L hL hSeg
  have hUnitF (x : X) : F x ∈ Icc (0:ℝ) 1 := by
    have hx : x ∈ ⋃ i, range (e i) := by rw [hCover]; exact mem_univ _
    obtain ⟨i,p,rfl⟩ := mem_iUnion.mp hx
    rw [hF]
    exact affine_triangle_cutoff_range (hUnit _) (hUnit _) (hUnit _) p.val p.property
  have hOld : Continuous u := hGlobal.continuous.comp (continuous_oldPoint C.lift.group)
  have : IsFiniteMeasure (OrbitSurface.area C.lift.group) :=
    ⟨lt_top_iff_ne_top.mpr (source_actual_area_finite C)⟩
  have hLp : MemLp (fun q => (u q : ℂ)) 2 (OrbitSurface.area C.lift.group) := by
    apply MemLp.of_bound (Complex.continuous_ofReal.comp hOld).aestronglyMeasurable 1
    exact Eventually.of_forall fun q => by
      have h : u q ∈ Icc (0:ℝ) 1 := hUnitF (oldPoint C.lift.group q)
      change ‖(u q:ℂ)‖ ≤ 1
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h.1]
      exact h.2
  refine ⟨F,hF,fun q => hUnitF _,hOld,hLp,?_,?_,
    filled_lipschitz_pullback_old_local_charts C root F L hGlobal⟩
  · have he := filled_piecewise_lipschitz_old_weak_energy C root F L hGlobal U K hU
      (fun i => (hFace i).mono (hSub i)) hAE
    apply he.trans
    rw [referenceFaceEnergy_eq_sum_slopes,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hS : 0 ≤ s i := affineTriangleSlopeSq_nonneg _ _ _
    have hiK : (K i:ℝ)^2=(A:ℝ)^2*s i := by
      simp only [K,NNReal.coe_mul,Real.coe_toNNReal _ (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt hS]
    refine (mul_le_mul' le_rfl ((measure_mono (hSub i)).trans (hArea i))).trans_eq ?_
    rw [hiK,←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul hS,
      ←ENNReal.ofReal_mul (by positivity : 0 ≤ 2*(A:ℝ)^2*M/(Real.sqrt 3/4))]
    congr 1
    have hs : Real.sqrt (3:ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    change 2*((A:ℝ)^2*s i)*M = (2*(A:ℝ)^2*M/(Real.sqrt 3/4))*(s i*(Real.sqrt 3/4))
    field_simp [hs]
  · let S := {x : FilledPoint C.lift.group | F x ≠ 0}
    have hS : MeasurableSet S := (isClosed_eq hGlobal.continuous continuous_const).measurableSet.compl
    have hSuppF : S ⊆ ⋃ i ∈ trianglesMeeting verts B, range (e i) := by
      intro p hp
      have hx : p ∈ ⋃ i,range (e i) := by rw [hCover]; exact mem_univ _
      obtain ⟨i,t,rfl⟩ := mem_iUnion.mp hx
      have hi : i ∈ trianglesMeeting verts B := by
        by_contra hn
        exact hp ((hF i t).trans (affine_face_zero_outside_support verts B h hSupp i hn t.val))
      exact mem_iUnion₂.mpr ⟨i,hi,t,rfl⟩
    have he := old_support_area_le_face_count C (trianglesMeeting verts B) (fun i => range (e i))
      S hS hSuppF M D (fun i _ => hArea i) (fun i _ => hD i)
    rw [oldFilledMeasure,Measure.map_apply (continuous_oldPoint C.lift.group).measurable hS] at he
    exact he

/-- The actual triangulation yields an actual weak-energy cutoff on
the unchanged old surface, with the exact reference affine values and
the original support obtained from those SAME faces. -/
theorem exists_original_affine_triangle_cutoff {I V : Type*} [Fintype I] [Fintype V]
    (root : FilledPoint C.lift.group) (verts : I → Fin 3 → V) (h : V → ℝ) (B : Finset V)
    (hUnit : ∀ v, h v ∈ Icc (0:ℝ) 1) (hSupp : ∀ v ∉ B, h v = 0)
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
    (M : ℝ) (hM : 0 ≤ M) (hArea : ∀ i, areaMeasure (actualWeight C) (range (e i)) ≤ ENNReal.ofReal M)
    (D : ℕ) (hD : ∀ i, (oldSupportCusps C (range (e i))).card ≤ D) :
    ∃ F : FilledPoint C.lift.group → ℝ, let u : OrbitSurface C.lift.group → ℝ := F ∘ oldPoint C.lift.group
      (∀ i p, F (e i p) = affineTriangleCutoff (h (verts i 0)) (h (verts i 1)) (h (verts i 2)) p.val) ∧
      (∀ q, u q ∈ Icc (0:ℝ) 1) ∧ Continuous u ∧ (MemLp (fun q => (u q : ℂ)) 2 (OrbitSurface.area C.lift.group)) ∧
      weakEnergy C.lift.group (fun q => (u q : ℂ)) ≤
        ENNReal.ofReal (2*(A:ℝ)^2*M/(Real.sqrt 3/4)) * referenceFaceEnergy verts h ∧
      OrbitSurface.area C.lift.group {q | u q ≠ 0} ≤
        (trianglesMeeting verts B).card * (ENNReal.ofReal M + D*ENNReal.ofReal capCircumference) := by
  obtain ⟨F,hValues,hRange,hCont,hLp,hEnergy,hAreaOld,_hLocal⟩ :=
    exists_original_affine_triangle_locally_lipschitz_cutoff C root verts h B hUnit hSupp
      e hClosed hCover hBary A hInv hSeg U hU hSub hAE M hM hArea D hD
  exact ⟨F,hValues,hRange,hCont,hLp,hEnergy,hAreaOld⟩

end WP.V5.Spectral.PlanarCutoffs
