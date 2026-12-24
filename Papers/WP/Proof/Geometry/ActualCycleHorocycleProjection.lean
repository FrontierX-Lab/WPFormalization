import Papers.WP.Proof.Geometry.PeriodicChainCircleFibers
import Papers.WP.Proof.Geometry.ActualHorocycleCutArcs
import Papers.WP.Proof.Geometry.ActualCuspHorocycles

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric unitInterval
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.PeriodicIntervalChains

namespace WP.Geometry.HyperbolicDirichlet

/-- Native original cut arcs, one for EACH original vertex of the actual smallest cycle.
Their SL frames are the original matrix words, with neither sign discarded. -/
def actualCycleCutArc (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) (P : SL(2, ℝ)) (Y : ℝ) (hY : 0 < Y)
    (k : Fin (actualVertexPeriod Γ hf o F hD i)) : I → ℍ :=
  framedHorocycleArc (actualVertexCycleFrame Γ hf o F hD i P k.val) Y hY
    (idealCornerLeft Γ o F hD ((actualVertexCycle Γ hf o F hD)^[k.val] i)
      (actualVertexCycleFrame Γ hf o F hD i P k.val))
    (idealCornerRight Γ o F hD ((actualVertexCycle Γ hf o F hD)^[k.val] i)
      (actualVertexCycleFrame Γ hf o F hD i P k.val))

/-- The map to the ORIGINAL ambient quotient, on the real finite union of native arcs. -/
def actualCycleArcProjection (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) (P : SL(2, ℝ)) (Y : ℝ) (hY : 0 < Y)
    (a : Fin (actualVertexPeriod Γ hf o F hD i) × I) : OrbitSurface Γ :=
  OrbitSurface.projection Γ (actualCycleCutArc Γ hf o F hD i P Y hY a.1 a.2)

/-- Native frames project to the SAME actual base-frame horocycle, with exactly the
original decreasing support coordinates. This is equality of original quotient points. -/
theorem actualCycleArcProjection_eq (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) (P : SL(2, ℝ)) (Y : ℝ) (hY : 0 < Y)
    (a : Fin (actualVertexPeriod Γ hf o F hD i) × I) :
    actualCycleArcProjection Γ hf o F hD i P Y hY a =
      OrbitSurface.projection Γ (framedHorocyclePoint P Y hY
        (chainPoint (cycleStripEndpoint Γ hf o F hD i P) a.1.val a.2)) := by
  have he := actualIdealCycle_right_succ Γ hf o F hD i P a.1.val
  change cycleStripEndpoint Γ hf o F hD i P (a.1.val+1) = _ at he
  unfold actualCycleArcProjection actualCycleCutArc framedHorocycleArc framedHorocyclePoint
  rw [← he]
  change OrbitSurface.projection Γ (((actualVertexWord Γ hf o F hD i a.1.val : SL(2, ℝ))*P) •
    (⟨⟨chainPoint (cycleStripEndpoint Γ hf o F hD i P) a.1.val a.2, Y⟩, hY⟩ : ℍ)) = _
  rw [mul_smul]
  exact OrbitSurface.projection_smul Γ (actualVertexWord Γ hf o F hD i a.1.val) _

/-- Actual constant-height upper-half-plane points agree with the EXISTING genuine
cyclic-quotient chart and its original ambient horocycle embedding. -/
theorem projection_framedHorocyclePoint (Γ : Subgroup SL(2, ℝ)) (γ : Γ)
    (P : SL(2, ℝ)) (q : ℝ)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q)
    (hq : q ≠ 0) (δ : ℝ) (hδ : 0 < δ) (x : ℝ) :
    OrbitSurface.projection Γ (framedHorocyclePoint P (actualHorocycleHeight q δ)
      (actualHorocycleHeight_pos q δ hq hδ) x) =
      actualHorocycle Γ γ P q hform δ (x : AddCircle q) := by
  let E := parabolicQuotientHomeomorph P γ q hform
  let z := framedHorocyclePoint P (actualHorocycleHeight q δ)
    (actualHorocycleHeight_pos q δ hq hδ) x
  have hc : E (OrbitSurface.projection (Subgroup.zpowers (γ : SL(2, ℝ))) z) =
      ((x : AddCircle q), cuspCutHeight q δ) := by
    change (((cuspCoordinates P z).1 : AddCircle q), (cuspCoordinates P z).2) = _
    simp [z, cuspCoordinates, horizontalCoordinates, framedHorocyclePoint,
      actualHorocycleHeight, cuspCutHeight]
  change cuspInclusion Γ γ (OrbitSurface.projection _ z) = cuspInclusion Γ γ (E.symm _)
  rw [← hc, E.symm_apply_apply]

/-- Exact factorization through the already established actual embedded horocycle. -/
theorem actualCycleArcProjection_factor (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) (P : SL(2, ℝ)) (γ : Γ) (q : ℝ)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q)
    (hq : q ≠ 0) (δ : ℝ) (hδ : 0 < δ)
    (a : Fin (actualVertexPeriod Γ hf o F hD i) × I) :
    actualCycleArcProjection Γ hf o F hD i P (actualHorocycleHeight q δ)
      (actualHorocycleHeight_pos q δ hq hδ) a =
      actualHorocycle Γ γ P q hform δ
        (chainCircleMap (cycleStripEndpoint Γ hf o F hD i P)
          (actualVertexPeriod Γ hf o F hD i) q a) := by
  rw [actualCycleArcProjection_eq]
  exact projection_framedHorocyclePoint Γ γ P q hform hq δ hδ _

/-- The actual native-arc map is continuous in the ORIGINAL quotient topology. -/
theorem continuous_actualCycleArcProjection (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) (P : SL(2, ℝ)) (Y : ℝ) (hY : 0 < Y) :
    Continuous (actualCycleArcProjection Γ hf o F hD i P Y hY) := by
  have hc : Continuous (fun x : ℝ => framedHorocyclePoint P Y hY x) := by
    apply (continuous_const_smul P).comp
    apply Continuous.upperHalfPlaneMk
    convert Complex.continuous_ofReal.add
      (continuous_const : Continuous (fun _ : ℝ => (Y : ℂ)*Complex.I)) using 1
    funext x
    apply Complex.ext <;> simp
  have hr (f : ℕ → ℝ) : Continuous (fun a : Fin (actualVertexPeriod Γ hf o F hD i) × I =>
      f a.1.val) :=
    (continuous_of_discreteTopology (f := fun k : Fin (actualVertexPeriod Γ hf o F hD i) =>
      f k.val)).comp continuous_fst
  have hp : Continuous (fun a : Fin (actualVertexPeriod Γ hf o F hD i) × I =>
      chainPoint (cycleStripEndpoint Γ hf o F hD i P) a.1.val a.2) :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul (hr _)).add
      ((continuous_subtype_val.comp continuous_snd).mul (hr (fun k =>
        cycleStripEndpoint Γ hf o F hD i P (k+1))))
  convert (OrbitSurface.continuous_projection Γ).comp (hc.comp hp) using 1
  funext a
  exact actualCycleArcProjection_eq Γ hf o F hD i P Y hY a


/-- Before quotienting, the native curve itself is the ACTUAL deck translate of the
same base-frame parametrization, in the original upper half-plane. -/
theorem actualCycleCutArc_eq (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) (P : SL(2, ℝ)) (Y : ℝ) (hY : 0 < Y)
    (k : Fin (actualVertexPeriod Γ hf o F hD i)) (t : I) :
    actualCycleCutArc Γ hf o F hD i P Y hY k t =
      (actualVertexWord Γ hf o F hD i k.val : SL(2, ℝ)) • framedHorocyclePoint P Y hY
        (chainPoint (cycleStripEndpoint Γ hf o F hD i P) k.val t) := by
  have he := actualIdealCycle_right_succ Γ hf o F hD i P k.val
  change cycleStripEndpoint Γ hf o F hD i P (k.val+1) = _ at he
  unfold actualCycleCutArc framedHorocycleArc framedHorocyclePoint
  rw [← he]
  change ((actualVertexWord Γ hf o F hD i k.val : SL(2, ℝ))*P) •
    (⟨⟨chainPoint (cycleStripEndpoint Γ hf o F hD i P) k.val t, Y⟩, hY⟩ : ℍ) = _
  exact mul_smul _ _ _

/-- A constructed common height makes EVERY native cycle arc lie in the SAME original D.
No tile-cover or cut-containment assumption is supplied. -/
theorem exists_cycle_arcs_in_dirichletCell (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) (P : SL(2, ℝ))
    (hpole : orderedDirichletVertex Γ o F hD i =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) Complex.I) :
    ∃ B : ℝ, 0 < B ∧ ∀ Y : ℝ, B < Y → ∀ hY : 0 < Y,
      ∀ k : Fin (actualVertexPeriod Γ hf o F hD i), ∀ t : I,
        actualCycleCutArc Γ hf o F hD i P Y hY k t ∈ dirichletCell Γ o := by
  obtain ⟨B, hB, hc⟩ := exists_cycle_base_strips Γ hf o F hD i P hpole
  refine ⟨B, hB, ?_⟩
  intro Y hBY hY k t
  let u : ℍ := ⟨⟨chainPoint (cycleStripEndpoint Γ hf o F hD i P) k.val t, Y⟩, hY⟩
  have hr : StrictAnti (cycleStripEndpoint Γ hf o F hD i P) :=
    actualIdealCycle_right_strictAnti Γ hf o F hD i P hpole
  have hu : Y = u.im := rfl
  have hm := (hc k.val k.isLt u (hu ▸ hBY)).mpr
    (chainPoint_bounds _ hr k.val t)
  rw [dirichletTile, mem_smul_set_iff_inv_smul_mem, inv_inv] at hm
  rw [actualCycleCutArc_eq]
  exact hm

end WP.Geometry.HyperbolicDirichlet
