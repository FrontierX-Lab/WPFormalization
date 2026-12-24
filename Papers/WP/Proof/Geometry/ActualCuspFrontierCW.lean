import Papers.WP.Proof.Geometry.FiniteCycleArcCW
import Papers.WP.Proof.Geometry.ActualIdealCycleBoundaryCircle

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric unitInterval _root_.Topology
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicCusps
open WP.Geometry.PeriodicIntervalChains WP.Topology.FiniteCycleArcs
open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.Geometry.HyperbolicDirichlet

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) (P : SL(2, ℝ))
    (hpole : orderedDirichletVertex Γ o F hD i =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) Complex.I)
    (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ) (q : ℝ) (hq : q ≠ 0)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q)
    (n : ℤ) (hn : n = 1 ∨ n = -1)
    (hword : actualVertexWord Γ hf o F hD i (actualVertexPeriod Γ hf o F hD i) = γ ^ n)
    (hpos : 0 < (n : ℝ) * q) (δ : ℝ) (hδ : 0 < δ) (hsmall : δ < 1 / 4)

include hpole hn hword hpos in
/-- The actual original native frontier map supplies the exact cyclic fibers. -/
theorem actualCuspFrontierArc_fibers
    (a b : Fin (actualVertexPeriod Γ hf o F hD i) × I) :
    actualCycleFrontierProjection Γ hf o F hD i P γ hγ q hform hq δ hδ hsmall a =
      actualCycleFrontierProjection Γ hf o F hD i P γ hγ q hform hq δ hδ hsmall b ↔
      cyclicEndpointRel (actualVertexPeriod Γ hf o F hD i) a b := by
  simpa only [actualCycleFrontierProjection, Subtype.mk.injEq] using
    actualCycleArcProjection_eq_iff Γ hf o F hD i P hpole γ hγ q hq hform n hn hword hpos
      δ hδ hsmall a b

/-- A genuine finite classical CW on the SAME actual cusp frontier. Its characteristic
maps are the original native arcs, rather than a replacement abstract circle model. -/
@[instance_reducible]
def actualCuspFrontierCW : CWComplex (univ : Set (frontier (cuspRegion Γ δ γ))) :=
  finiteCycleCW (actualVertexPeriod Γ hf o F hD i)
    (actualCycleFrontierProjection Γ hf o F hD i P γ hγ q hform hq δ hδ hsmall)
    (actualCycleFrontierProjection_isQuotientMap Γ hf o F hD i P hpole γ hγ q hq hform
      n hn hword hpos δ hδ hsmall).continuous
    (actualCycleFrontierProjection_isQuotientMap Γ hf o F hD i P hpole γ hγ q hq hform
      n hn hword hpos δ hδ hsmall).surjective
    (actualCuspFrontierArc_fibers Γ hf o F hD i P hpole γ hγ q hq hform n hn hword hpos
      δ hδ hsmall)

theorem actualCuspFrontierCW_finite :
    let _ : CWComplex (univ : Set (frontier (cuspRegion Γ δ γ))) :=
      actualCuspFrontierCW Γ hf o F hD i P hpole γ hγ q hq hform n hn hword hpos δ hδ hsmall
    RelCWComplex.Finite (univ : Set (frontier (cuspRegion Γ δ γ))) := by
  let A := actualCycleFrontierProjection Γ hf o F hD i P γ hγ q hform hq δ hδ hsmall
  have hQ := actualCycleFrontierProjection_isQuotientMap Γ hf o F hD i P hpole
    γ hγ q hq hform n hn hword hpos δ hδ hsmall
  exact finiteCycleCW_finite (actualVertexPeriod Γ hf o F hD i) A hQ.continuous hQ.surjective
    (actualCuspFrontierArc_fibers Γ hf o F hD i P hpole γ hγ q hq hform n hn hword hpos
      δ hδ hsmall)

theorem actualCuspFrontierCW_card :
    Nat.card ((actualCuspFrontierCW Γ hf o F hD i P hpole γ hγ q hq hform n hn hword hpos
      δ hδ hsmall).cell 0) = actualVertexPeriod Γ hf o F hD i ∧
    Nat.card ((actualCuspFrontierCW Γ hf o F hD i P hpole γ hγ q hq hform n hn hword hpos
      δ hδ hsmall).cell 1) = actualVertexPeriod Γ hf o F hD i :=
  ⟨Nat.card_fin _, Nat.card_fin _⟩

/-- Every closed arc parameter is EXACTLY its original native projection. -/
theorem actualCuspFrontierCW_native (k : Fin (actualVertexPeriod Γ hf o F hD i)) (t : I) :
    ((actualCuspFrontierCW Γ hf o F hD i P hpole γ hγ q hq hform n hn hword hpos δ hδ hsmall).map
      1 k ![2 * (t : ℝ) - 1]).val =
      actualCycleArcProjection Γ hf o F hD i P (actualHorocycleHeight q δ)
        (actualHorocycleHeight_pos q δ hq hδ) (k, t) := by
  change (actualCycleFrontierProjection Γ hf o F hD i P γ hγ q hform hq δ hδ hsmall
    (k, arcParameter ![2 * (t : ℝ) - 1])).val = _
  rw [arcParameter_affine]
  rfl

/-- The zero cells are the exact original parameter-zero endpoint fibers. -/
theorem actualCuspFrontierCW_vertices (k : Fin (actualVertexPeriod Γ hf o F hD i)) :
    ((actualCuspFrontierCW Γ hf o F hD i P hpole γ hγ q hq hform n hn hword hpos δ hδ hsmall).map
      0 k ![]).val =
      actualCycleArcProjection Γ hf o F hD i P (actualHorocycleHeight q δ)
        (actualHorocycleHeight_pos q δ hq hδ) (k, 0) := rfl

include hpole hn hword hpos in
/-- A one-piece minimal cycle is a genuine single loop: its two native endpoints agree. -/
theorem actualCuspFrontier_single_cycle_loop
    (hm : actualVertexPeriod Γ hf o F hD i = 1)
    (k : Fin (actualVertexPeriod Γ hf o F hD i)) :
    actualCycleFrontierProjection Γ hf o F hD i P γ hγ q hform hq δ hδ hsmall (k, 1) =
      actualCycleFrontierProjection Γ hf o F hD i P γ hγ q hform hq δ hδ hsmall (k, 0) := by
  apply (actualCuspFrontierArc_fibers Γ hf o F hD i P hpole γ hγ q hq hform n hn hword hpos
    δ hδ hsmall _ _).mpr
  refine Or.inr (Or.inl ⟨rfl, rfl, ?_⟩)
  have : Subsingleton (Fin (actualVertexPeriod Γ hf o F hD i)) := by rw [hm]; infer_instance
  exact this.elim _ _

/-- The original five ordinary geometric inputs construct all primitive/frame/depth data
and a finite CW whose cells are the actual native arcs on the same actual cusp frontier. -/
theorem exists_actual_cusp_frontier_CW (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ)
    (ho : OrbitSurface.projection Γ o ∈ deepParabolicTruncation Γ (1 / 8)) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) (hi : ‖orderedDirichletVertex Γ o F hD i‖ = 1) :
    ∃ γ ∈ finiteMeetingPrimitiveLifts Γ hf o ho,
    ∃ (hγ : γ ∈ primitiveParabolics Γ) (P : SL(2, ℝ)) (q : ℝ) (hq : q ≠ 0)
      (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q)
      (hpole : orderedDirichletVertex Γ o F hD i =
        kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) Complex.I)
      (n : ℤ) (hn : n = 1 ∨ n = -1)
      (hword : actualVertexWord Γ hf o F hD i (actualVertexPeriod Γ hf o F hD i) = γ ^ n)
      (hpos : 0 < (n : ℝ) * q) (δ : ℝ) (hδ : 0 < δ) (hsmall : δ < 1 / 8),
    let quarter : δ < 1 / 4 := hsmall.trans (by norm_num);
    let c := actualCuspFrontierCW Γ hf o F hD i P hpole γ hγ q hq hform n hn hword hpos
      δ hδ quarter;
    (∀ (k : Fin (actualVertexPeriod Γ hf o F hD i)) (t : I),
      actualCycleCutArc Γ hf o F hD i P (actualHorocycleHeight q δ)
        (actualHorocycleHeight_pos q δ hq hδ) k t ∈ dirichletCell Γ o) ∧
    (let _ : CWComplex (univ : Set (frontier (cuspRegion Γ δ γ))) := c;
      RelCWComplex.Finite (univ : Set (frontier (cuspRegion Γ δ γ)))) ∧
    Nat.card (c.cell 0) = actualVertexPeriod Γ hf o F hD i ∧
    Nat.card (c.cell 1) = actualVertexPeriod Γ hf o F hD i ∧
    (∀ (k : Fin (actualVertexPeriod Γ hf o F hD i)) (t : I),
      (c.map 1 k ![2 * (t : ℝ) - 1]).val =
        actualCycleArcProjection Γ hf o F hD i P (actualHorocycleHeight q δ)
          (actualHorocycleHeight_pos q δ hq hδ) (k, t)) ∧
    (∀ (k : Fin (actualVertexPeriod Γ hf o F hD i)),
      (c.map 0 k ![]).val =
        actualCycleArcProjection Γ hf o F hD i P (actualHorocycleHeight q δ)
          (actualHorocycleHeight_pos q δ hq hδ) (k, 0)) := by
  obtain ⟨γ, hγF, hγ, P, q, hq, hform, hpole, n, hn, hword, hpos, δ, hδ, hsmall,
    harcs, _, _, _⟩ := exists_actual_ideal_cycle_boundary_circle Γ hf o ho F hD i hi
  have quarter : δ < 1 / 4 := hsmall.trans (by norm_num)
  refine ⟨γ, hγF, hγ, P, q, hq, hform, hpole, n, hn, hword, hpos, δ, hδ, hsmall,
    harcs, actualCuspFrontierCW_finite Γ hf o F hD i P hpole γ hγ q hq hform n hn hword hpos
      δ hδ quarter, ?_, ?_, ?_, ?_⟩
  · exact (actualCuspFrontierCW_card Γ hf o F hD i P hpole γ hγ q hq hform n hn hword hpos
      δ hδ quarter).1
  · exact (actualCuspFrontierCW_card Γ hf o F hD i P hpole γ hγ q hq hform n hn hword hpos
      δ hδ quarter).2
  · exact actualCuspFrontierCW_native Γ hf o F hD i P hpole γ hγ q hq hform n hn hword hpos
      δ hδ quarter
  · exact actualCuspFrontierCW_vertices Γ hf o F hD i P hpole γ hγ q hq hform n hn hword hpos
      δ hδ quarter

end WP.Geometry.HyperbolicDirichlet
