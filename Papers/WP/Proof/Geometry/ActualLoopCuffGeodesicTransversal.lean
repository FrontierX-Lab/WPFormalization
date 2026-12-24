import Papers.WP.Proof.Geometry.ActualLoopCuffSimpleTransversal
import Papers.WP.Proof.Geometry.HyperbolicDisjointRepresentatives
import Papers.WP.Proof.Local.ConformalWitness.IntersectionCandidate.ActualSingleCrossingPositive
import Papers.WP.Proof.Local.ConformalWitness.IntersectionCandidate.StraightenedLiftCrossing

/-! A named actual fine loop cuff has an actual simple primitive geodesic
dual crossing it once and avoiding all retained cuffs. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut

open PrimitiveAxisBridge FreeLoops
open GlobalFactory WP.Geometry.HyperbolicCusps
open WP.External.ShortLoopStraighteningGeometry WP.External.HyperbolicPacking
open WP.V5.Local.ConformalWitness.IntersectionCandidate
open WP.V5.BoundaryRelabelProposal
  (primitive_loop_trace_image primitive_loop_simple_of_period_injective)

/-- True geodesic straightening preserves the single named cuff crossing
and every retained-cut avoidance property in the same original surface. -/
theorem exists_native_loop_cuff_geodesic_transversal
    (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    {n r : ℕ} (κ : Fin r → Classes.Primitive Δ) (hi : Injective κ)
    (hs : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ i)).axis)
      (Ico 0 (Classes.length Δ (κ i))))
    (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
    (hf : OrbitSurface.area Δ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Δ)
    (e : Fin r) (hLoop : let D := cutData Δ κ hi hs hd hf β
      D.edgeVertex (e, 0) = D.edgeVertex (e, 1)) :
    ∃ a : PrimitiveAxis (DeckGroup Δ) univ,
      (primitiveLoop Δ a).Simple ∧
      InjOn (OrbitSurface.projection Δ ∘ a.axis) (Ico 0 a.period) ∧
      SingleCrossing (primitiveLoop Δ (Classes.representative Δ (κ e))) (primitiveLoop Δ a) ∧
      ∀ j, j ≠ e → Disjoint (primitiveLoop Δ a).trace (Classes.trace Δ (κ j)) := by
  obtain ⟨f, _, hfSimple, _, _, hCross, hDis⟩ :=
    exists_native_loop_cuff_single_crossing_transversal Δ κ hi hs hd hf β e hLoop
  let b := Classes.representative Δ (κ e)
  have hbSimple : (primitiveLoop Δ b).Simple :=
    primitive_loop_simple_of_period_injective Δ b (hs e)
  have hPositive := original_simple_single_crossing_positive Δ (primitiveLoop Δ b) f
    hbSimple hfSimple hCross
  obtain ⟨a, hHom, haSimple, haInj, _, _⟩ :=
    exists_simple_primitive_geodesic_of_simple_positive Δ f hfSimple hPositive
  have hbHom : (primitiveLoop Δ b).FreelyHomotopic (primitiveLoop Δ b) :=
    ⟨ContinuousMap.HomotopyWith.refl _ (primitiveLoop Δ b).closed⟩
  have hOnce := primitiveSingleCrossing_of_original_lifts Δ (primitiveLoop Δ b) f b a
    hbSimple hfSimple hCross hbSimple haSimple hbHom hHom
  refine ⟨a, haSimple, haInj, hOnce, fun j hj => ?_⟩
  let jAxis := Classes.representative Δ (κ j)
  let g := primitiveLoop Δ jAxis
  have hgSimple : g.Simple := primitive_loop_simple_of_period_injective Δ jAxis (hs j)
  have hgHom : g.FreelyHomotopic g := ⟨ContinuousMap.HomotopyWith.refl _ g.closed⟩
  have hgTrace : g.trace = Classes.trace Δ (κ j) := primitive_loop_trace_image Δ jAxis
  have hOther : Disjoint f.trace g.trace := by rw [hgTrace]; exact hDis j hj
  rcases primitiveAxis_disjoint_representatives Δ a jAxis f g hfSimple hgSimple
      (Or.inl hHom) (Or.inl hgHom) hOther with he | hDisj
  · have he' : Classes.classOf Δ a = κ j := he.trans (Classes.class_representative Δ _)
    obtain ⟨p, hp, _⟩ := hOnce
    have hp' : p ∈ (primitiveLoop Δ b).trace ∩ (primitiveLoop Δ a).trace :=
      hp.symm ▸ mem_singleton p
    have hbTrace : (primitiveLoop Δ b).trace = Classes.trace Δ (κ e) :=
      primitive_loop_trace_image Δ b
    have haTrace : (primitiveLoop Δ a).trace = Classes.trace Δ (κ j) := by
      rw [← he', Classes.trace_classOf]
      exact primitive_loop_trace_image Δ a
    exact (Set.disjoint_left.mp (hd e j hj.symm) (hbTrace ▸ hp'.1) (haTrace ▸ hp'.2)).elim
  · rw [primitive_loop_trace_image Δ a]
    exact hDisj

end WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut
