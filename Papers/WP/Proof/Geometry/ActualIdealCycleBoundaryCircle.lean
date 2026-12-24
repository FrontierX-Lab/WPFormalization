import Papers.WP.Proof.Geometry.ActualCycleBoundaryQuotient

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric unitInterval Topology
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.PeriodicIntervalChains

namespace WP.Geometry.HyperbolicDirichlet

/-- Positive displacement of the SAME signed primitive word is the absolute value of
its SAME original period. Neither primitive direction nor central SL sign is discarded. -/
theorem primitive_positive_shift_abs (q : ℝ) (n : ℤ) (hn : n = 1 ∨ n = -1)
    (hpos : 0 < (n : ℝ) * q) : (n : ℝ)*q=|q| := by
  rcases hn with rfl | rfl
  · norm_num at hpos ⊢
    exact (abs_of_pos hpos).symm
  · norm_num at hpos ⊢
    rw [abs_of_neg (by linarith : q < 0)]

theorem signed_period_eq_abs_or_neg (q : ℝ) : q=|q| ∨ q= -|q| := by
  by_cases h : 0 ≤ q
  · exact Or.inl (abs_of_nonneg h).symm
  · right
    rw [abs_of_neg (lt_of_not_ge h), neg_neg]

/-- The actual whole native cycle covers exactly one original absolute cusp period. -/
theorem actualCycle_endpoint_abs_period (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) (P : SL(2, ℝ))
    (hpole : orderedDirichletVertex Γ o F hD i =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) Complex.I)
    (γ : Γ) (q : ℝ) (hq : q ≠ 0)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q)
    (n : ℤ) (hn : n = 1 ∨ n = -1)
    (hword : actualVertexWord Γ hf o F hD i (actualVertexPeriod Γ hf o F hD i) = γ ^ n)
    (hpos : 0 < (n : ℝ) * q) :
    cycleStripEndpoint Γ hf o F hD i P (actualVertexPeriod Γ hf o F hD i) =
      cycleStripEndpoint Γ hf o F hD i P 0 - |q| := by
  have hW : inFrame P (actualVertexWord Γ hf o F hD i (actualVertexPeriod Γ hf o F hD i)) =
      unipotent ((n : ℝ) * q) ∨
    inFrame P (actualVertexWord Γ hf o F hD i (actualVertexPeriod Γ hf o F hD i)) =
      -unipotent ((n : ℝ) * q) := by
    rw [hword, Subgroup.coe_zpow]
    exact signed_inFrame_zpow P γ q hq hform n
  have hh := cycle_endpoint_period_shift Γ hf o F hD i P hpole _ hW
  rwa [primitive_positive_shift_abs q n hn hpos] at hh

/-- This is only the established ORIGINAL horocycle embedding restricted to its proved
frontier image. Its inverse continuity is inherited from the proved closed embedding. -/
def actualHorocycleFrontierHomeomorph (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ) (P : SL(2, ℝ)) (q : ℝ)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q)
    (hq : q ≠ 0) (δ : ℝ) (hδ : 0 < δ) (hδsmall : δ < 1 / 4) :
    AddCircle q ≃ₜ frontier (cuspRegion Γ δ γ) :=
  (actualHorocycle_isClosedEmbedding Γ γ hγ P q hform hq δ hδ
    hδsmall).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (frontier_cuspRegion Γ γ hγ P q hform hq δ hδ hδsmall).symm)

/-- The codomain is the actual frontier with its subspace topology. Its value is the
original quotient projection of the original native-frame arc, not a model circle point. -/
def actualCycleFrontierProjection (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) (P : SL(2, ℝ))
    (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ) (q : ℝ)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q)
    (hq : q ≠ 0) (δ : ℝ) (hδ : 0 < δ) (hδsmall : δ < 1 / 4)
    (a : Fin (actualVertexPeriod Γ hf o F hD i) × I) : frontier (cuspRegion Γ δ γ) :=
  ⟨actualCycleArcProjection Γ hf o F hD i P (actualHorocycleHeight q δ)
    (actualHorocycleHeight_pos q δ hq hδ) a, by
      rw [frontier_cuspRegion Γ γ hγ P q hform hq δ hδ hδsmall,
        actualCycleArcProjection_factor Γ hf o F hD i P γ q hform hq δ hδ a]
      exact ⟨_, rfl⟩⟩

/-- Continuity, actual compactness and actual quotient Hausdorffness prove the true
arc attachment is a quotient map. Every real native arc is represented. -/
theorem actualCycleFrontierProjection_isQuotientMap (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤)
    (o : ℍ) (F : Finset Γ) (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) (P : SL(2, ℝ))
    (hpole : orderedDirichletVertex Γ o F hD i =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) Complex.I)
    (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ) (q : ℝ) (hq : q ≠ 0)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q)
    (n : ℤ) (hn : n = 1 ∨ n = -1)
    (hword : actualVertexWord Γ hf o F hD i (actualVertexPeriod Γ hf o F hD i) = γ ^ n)
    (hpos : 0 < (n : ℝ) * q) (δ : ℝ) (hδ : 0 < δ) (hδsmall : δ < 1 / 4) :
    IsQuotientMap (actualCycleFrontierProjection Γ hf o F hD i P γ hγ q hform hq δ hδ hδsmall) := by
  have hr : StrictAnti (cycleStripEndpoint Γ hf o F hD i P) :=
    actualIdealCycle_right_strictAnti Γ hf o F hD i P hpole
  have hp := actualCycle_endpoint_abs_period Γ hf o F hD i P hpole γ q hq hform n hn hword hpos
  have hfib := chainCircleMap_isQuotientMap _ hr _ (actualVertexPeriod_pos Γ hf o F hD i)
    q |q| (abs_pos.mpr hq) (signed_period_eq_abs_or_neg q) hp
  have he : actualCycleFrontierProjection Γ hf o F hD i P γ hγ q hform hq δ hδ hδsmall =
      (actualHorocycleFrontierHomeomorph Γ γ hγ P q hform hq δ hδ hδsmall) ∘
        chainCircleMap (cycleStripEndpoint Γ hf o F hD i P)
          (actualVertexPeriod Γ hf o F hD i) q := by
    funext a
    apply Subtype.ext
    exact actualCycleArcProjection_factor Γ hf o F hD i P γ q hform hq δ hδ a
  rw [he]
  exact (actualHorocycleFrontierHomeomorph Γ γ hγ P q hform hq δ hδ
    hδsmall).isQuotientMap.comp hfib

/-- Complete native-arc fibers in the original ambient surface: only the actual cyclic
adjacent endpoints are identified, including the final→first pair and m=1. -/
theorem actualCycleArcProjection_eq_iff (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) (P : SL(2, ℝ))
    (hpole : orderedDirichletVertex Γ o F hD i =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) Complex.I)
    (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ) (q : ℝ) (hq : q ≠ 0)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q)
    (n : ℤ) (hn : n = 1 ∨ n = -1)
    (hword : actualVertexWord Γ hf o F hD i (actualVertexPeriod Γ hf o F hD i) = γ ^ n)
    (hpos : 0 < (n : ℝ) * q) (δ : ℝ) (hδ : 0 < δ) (hδsmall : δ < 1 / 4)
    (a b : Fin (actualVertexPeriod Γ hf o F hD i) × I) :
    actualCycleArcProjection Γ hf o F hD i P (actualHorocycleHeight q δ)
      (actualHorocycleHeight_pos q δ hq hδ) a =
      actualCycleArcProjection Γ hf o F hD i P (actualHorocycleHeight q δ)
        (actualHorocycleHeight_pos q δ hq hδ) b ↔
      cyclicEndpointRel (actualVertexPeriod Γ hf o F hD i) a b := by
  rw [actualCycleArcProjection_factor Γ hf o F hD i P γ q hform hq δ hδ a,
    actualCycleArcProjection_factor Γ hf o F hD i P γ q hform hq δ hδ b,
    (actualHorocycle_isClosedEmbedding Γ γ hγ P q hform hq δ hδ hδsmall).injective.eq_iff]
  exact chainCircleMap_eq_iff _ (actualIdealCycle_right_strictAnti Γ hf o F hD i P hpole)
    _ q |q| (abs_pos.mpr hq) (signed_period_eq_abs_or_neg q)
    (actualCycle_endpoint_abs_period Γ hf o F hD i P hpole γ q hq hform n hn hword hpos) a b

/-- The genuine quotient of the EXPLICIT cyclic endpoint relation is the same actual
cusp frontier. No EqvGen enlargement or arbitrary replacement cell is used. -/
def actualCycleBoundaryHomeomorph (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) (P : SL(2, ℝ))
    (hpole : orderedDirichletVertex Γ o F hD i =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) Complex.I)
    (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ) (q : ℝ) (hq : q ≠ 0)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q)
    (n : ℤ) (hn : n = 1 ∨ n = -1)
    (hword : actualVertexWord Γ hf o F hD i (actualVertexPeriod Γ hf o F hD i) = γ ^ n)
    (hpos : 0 < (n : ℝ) * q) (δ : ℝ) (hδ : 0 < δ) (hδsmall : δ < 1 / 4) :
    Quotient (cyclicEndpointSetoid (actualVertexPeriod Γ hf o F hD i)) ≃ₜ
      frontier (cuspRegion Γ δ γ) :=
  (chainCircleQuotientHomeomorph _ (actualIdealCycle_right_strictAnti Γ hf o F hD i P hpole)
    _ (actualVertexPeriod_pos Γ hf o F hD i) q |q| (abs_pos.mpr hq)
    (signed_period_eq_abs_or_neg q)
    (actualCycle_endpoint_abs_period Γ hf o F hD i P hpole γ q hq hform n hn hword hpos)).trans
      (actualHorocycleFrontierHomeomorph Γ γ hγ P q hform hq δ hδ hδsmall)

/-- The induced homeomorphism commutes EXACTLY with the actual upper-half-plane arc
projection on every parameter, not only up to an unspecified abstract equivalence. -/
theorem actualCycleBoundaryHomeomorph_mk (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) (P : SL(2, ℝ))
    (hpole : orderedDirichletVertex Γ o F hD i =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) Complex.I)
    (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ) (q : ℝ) (hq : q ≠ 0)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q)
    (n : ℤ) (hn : n = 1 ∨ n = -1)
    (hword : actualVertexWord Γ hf o F hD i (actualVertexPeriod Γ hf o F hD i) = γ ^ n)
    (hpos : 0 < (n : ℝ) * q) (δ : ℝ) (hδ : 0 < δ) (hδsmall : δ < 1 / 4)
    (a : Fin (actualVertexPeriod Γ hf o F hD i) × I) :
    (actualCycleBoundaryHomeomorph Γ hf o F hD i P hpole γ hγ q hq hform n hn hword hpos
      δ hδ hδsmall (Quotient.mk _ a)).val =
      actualCycleArcProjection Γ hf o F hD i P (actualHorocycleHeight q δ)
        (actualHorocycleHeight_pos q δ hq hδ) a := by
  exact (actualCycleArcProjection_factor Γ hf o F hD i P γ q hform hq δ hδ a).symm


/-- Original-object producer: a real small cut is CONSTRUCTED, all native arcs lie in
the SAME D, and their exact endpoint quotient is the SAME actual cusp frontier circle.
No cover, arc table, quotient topology or desired attachment property is an input. -/
theorem exists_actual_ideal_cycle_boundary_circle (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ)
    (ho : OrbitSurface.projection Γ o ∈ deepParabolicTruncation Γ (1 / 8)) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) (hi : ‖orderedDirichletVertex Γ o F hD i‖ = 1) :
    ∃ γ ∈ finiteMeetingPrimitiveLifts Γ hf o ho,
    ∃ (hγ : γ ∈ primitiveParabolics Γ) (P : SL(2, ℝ)) (q : ℝ) (hq : q ≠ 0)
      (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q)
      (_hpole : orderedDirichletVertex Γ o F hD i =
        kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) Complex.I)
      (n : ℤ) (_hn : n = 1 ∨ n = -1)
      (_hword : actualVertexWord Γ hf o F hD i (actualVertexPeriod Γ hf o F hD i) = γ ^ n)
      (_hpos : 0 < (n : ℝ) * q) (δ : ℝ) (hδ : 0 < δ) (hδsmall : δ < 1 / 8),
    (∀ (k : Fin (actualVertexPeriod Γ hf o F hD i)) (t : I),
      actualCycleCutArc Γ hf o F hD i P (actualHorocycleHeight q δ)
        (actualHorocycleHeight_pos q δ hq hδ) k t ∈ dirichletCell Γ o) ∧
    IsQuotientMap (actualCycleFrontierProjection Γ hf o F hD i P γ hγ q hform hq δ hδ
      (hδsmall.trans (by norm_num : (1/8:ℝ)<1/4))) ∧
    (∀ a b : Fin (actualVertexPeriod Γ hf o F hD i) × I,
      actualCycleArcProjection Γ hf o F hD i P (actualHorocycleHeight q δ)
        (actualHorocycleHeight_pos q δ hq hδ) a =
      actualCycleArcProjection Γ hf o F hD i P (actualHorocycleHeight q δ)
        (actualHorocycleHeight_pos q δ hq hδ) b ↔
      cyclicEndpointRel (actualVertexPeriod Γ hf o F hD i) a b) ∧
    ∃ E : Quotient (cyclicEndpointSetoid (actualVertexPeriod Γ hf o F hD i)) ≃ₜ
        frontier (cuspRegion Γ δ γ),
      (∀ a : Fin (actualVertexPeriod Γ hf o F hD i) × I,
        (E (Quotient.mk _ a)).val = actualCycleArcProjection Γ hf o F hD i P
          (actualHorocycleHeight q δ) (actualHorocycleHeight_pos q δ hq hδ) a) ∧
      ∀ j : Fin (dirichletVertices Γ o F).card,
        (∃ a : Γ, kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (a : SL(2, ℝ)))
          (orderedDirichletVertex Γ o F hD i) = orderedDirichletVertex Γ o F hD j) ↔
        ∃ k : ℕ, k < actualVertexPeriod Γ hf o F hD i ∧
          (actualVertexCycle Γ hf o F hD)^[k] i = j := by
  obtain ⟨γ, hγF, P, q, n, hq, hn, hform, hpole, hword, hpos, _, horbit⟩ :=
    exists_actual_primitive_ideal_cycle Γ hf o ho F hD i hi
  have hγ := ((mem_finiteMeetingPrimitiveLifts Γ hf o ho γ).mp hγF).1
  obtain ⟨B, hB, hmem⟩ := exists_cycle_arcs_in_dirichletCell Γ hf o F hD i P hpole
  obtain ⟨δ, hδ, hδsmall, hheight⟩ := exists_uniform_horocycle_depth
    (fun _ : Unit => q) (fun _ : Unit => B) (fun _ => hq) (fun _ => hB)
  have hquarter : δ < 1 / 4 := hδsmall.trans (by norm_num)
  refine ⟨γ, hγF, hγ, P, q, hq, hform, hpole, n, hn, hword, hpos, δ, hδ, hδsmall,
    hmem _ (hheight ()) _, ?_, ?_,
    actualCycleBoundaryHomeomorph Γ hf o F hD i P hpole γ hγ q hq hform n hn hword
      hpos δ hδ hquarter, ?_, horbit⟩
  · exact actualCycleFrontierProjection_isQuotientMap Γ hf o F hD i P hpole γ hγ q hq
      hform n hn hword hpos δ hδ hquarter
  · exact actualCycleArcProjection_eq_iff Γ hf o F hD i P hpole γ hγ q hq hform n hn
      hword hpos δ hδ hquarter
  · exact actualCycleBoundaryHomeomorph_mk Γ hf o F hD i P hpole γ hγ q hq hform n hn
      hword hpos δ hδ hquarter

end WP.Geometry.HyperbolicDirichlet
