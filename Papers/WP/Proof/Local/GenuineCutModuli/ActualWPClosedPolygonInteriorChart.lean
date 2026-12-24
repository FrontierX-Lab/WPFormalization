import Papers.WP.Proof.Local.GenuineCutModuli.ActualWPClosedPolygonRadialRetraction
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-! The marked center is in the open image of the actual interior of
the original polygon. This gives its complex coordinate before any
comparison with the geometric chart on the original orbit surface. -/

noncomputable section

namespace WP.Topology.CanonicalOrientableEuler

open LeanEval.Topology.ClassificationOfSurfaces
open _root_.Topology Metric Set

/-- The actual open interior of the closed-unit-disk presentation. -/
def actualWPClosedPolygonInterior : TopologicalSpace.Opens ℂ :=
  ⟨ball (0 : ℂ) 1, isOpen_ball⟩

private theorem actualWPClosedPolygonInterior_nonempty :
    Nonempty actualWPClosedPolygonInterior :=
  ⟨⟨0, mem_ball_self one_pos⟩⟩

private def actualWPClosedPolygonInterior_closed (x : actualWPClosedPolygonInterior) :
    Complex.ClosedUnitDisc := ⟨x.val, ball_subset_closedBall x.property⟩

/-- The actual quotient arrow restricted to the original open disk. -/
def actualWPClosedPolygonInteriorInclusion (p : ℕ) (x : actualWPClosedPolygonInterior) :
    Model p 0 := Quot.mk (OrientableRel p 0) (actualWPClosedPolygonInterior_closed x)

/-- Singleton interior fibers make the original disk inclusion an open
embedding in its actual marked polygon quotient. -/
theorem actualWPClosedPolygonInteriorInclusion_isOpenEmbedding (p : ℕ) (hp : 1 ≤ p) :
    IsOpenEmbedding (actualWPClosedPolygonInteriorInclusion p) := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact continuous_quot_mk.comp (continuous_subtype_val.subtype_mk _)
  · intro x y h
    have e := quotient_interior_injective p 0 (.inl hp) (actualWPClosedPolygonInterior_closed x)
      (actualWPClosedPolygonInterior_closed y) (mem_ball_zero_iff.mp x.property) h
    exact Subtype.ext (congrArg (fun z : Complex.ClosedUnitDisc => z.val) e)
  · intro S hS
    obtain ⟨U, hU, hSU⟩ := isOpen_induced_iff.mp hS
    have hpre : Quot.mk (OrientableRel p 0) ⁻¹' (actualWPClosedPolygonInteriorInclusion p '' S) =
        (Subtype.val : Complex.ClosedUnitDisc → ℂ) ⁻¹' (U ∩ ball (0 : ℂ) 1) := by
      ext x
      constructor
      · rintro ⟨y, hy, he⟩
        have hEq := quotient_interior_injective p 0 (.inl hp)
          (actualWPClosedPolygonInterior_closed y) x (mem_ball_zero_iff.mp y.property) he
        have hVal : y.val = x.val := congrArg (fun z : Complex.ClosedUnitDisc => z.val) hEq
        have hY : y.val ∈ U := by
          change y ∈ ((Subtype.val : actualWPClosedPolygonInterior → ℂ) ⁻¹' U)
          rw [hSU]
          exact hy
        exact ⟨hVal ▸ hY, hVal ▸ y.property⟩
      · rintro ⟨hx, hball⟩
        let y : actualWPClosedPolygonInterior := ⟨x.val, hball⟩
        have hY : y ∈ S := hSU ▸ hx
        exact ⟨y, hY, congrArg (Quot.mk (OrientableRel p 0)) (Subtype.ext rfl)⟩
    apply isQuotientMap_quot_mk.isCoinducing.isOpen_preimage.mp
    rw [hpre]
    exact (hU.inter isOpen_ball).preimage continuous_subtype_val

/-- Original complex coordinate at the marked center of the polygon. -/
def actualWPClosedPolygonInteriorChart (p : ℕ) (hp : 1 ≤ p) :
    OpenPartialHomeomorph (Model p 0) ℂ := by
  let : Nonempty actualWPClosedPolygonInterior := actualWPClosedPolygonInterior_nonempty
  let E := (actualWPClosedPolygonInteriorInclusion_isOpenEmbedding p hp).toOpenPartialHomeomorph
    (actualWPClosedPolygonInteriorInclusion p)
  let O := actualWPClosedPolygonInterior.openPartialHomeomorphSubtypeCoe
    actualWPClosedPolygonInterior_nonempty
  exact E.symm.trans' O rfl

/-- The original interior coordinate recovers every point of the actual disk. -/
theorem actualWPClosedPolygonInteriorChart_readout (p : ℕ) (hp : 1 ≤ p)
    (x : actualWPClosedPolygonInterior) :
    actualWPClosedPolygonInteriorInclusion p x ∈ (actualWPClosedPolygonInteriorChart p hp).source ∧
      actualWPClosedPolygonInteriorChart p hp
        (actualWPClosedPolygonInteriorInclusion p x) = x.val := by
  let : Nonempty actualWPClosedPolygonInterior := actualWPClosedPolygonInterior_nonempty
  let e := actualWPClosedPolygonInteriorInclusion_isOpenEmbedding p hp
  let E := e.toOpenPartialHomeomorph (actualWPClosedPolygonInteriorInclusion p)
  constructor
  · change actualWPClosedPolygonInteriorInclusion p x ∈ E.target
    exact E.map_source (mem_univ x)
  · change (E.symm (actualWPClosedPolygonInteriorInclusion p x)).val = x.val
    exact congrArg Subtype.val (e.toOpenPartialHomeomorph_left_inv _)

/-- The marked point of the actual quotient is the zero of this chart. -/
theorem actualWPClosedPolygonInteriorChart_center (p : ℕ) (hp : 1 ≤ p) :
    actualClosedPolygonCenter p ∈ (actualWPClosedPolygonInteriorChart p hp).source ∧
      actualWPClosedPolygonInteriorChart p hp (actualClosedPolygonCenter p) = 0 :=
  actualWPClosedPolygonInteriorChart_readout p hp ⟨0, mem_ball_self one_pos⟩

end WP.Topology.CanonicalOrientableEuler
