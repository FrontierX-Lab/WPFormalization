import Papers.WP.Proof.Geometry.GeometricNodalCurveFamilies
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! The true smooth and nodal field charts restrict along open immersions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.Geometry.Prestable

variable {K : Type} [Field K] {X U : Scheme.{0}}
  (q : X ⟶ Spec (CommRingCat.of K)) (u : U ⟶ X) [IsOpenImmersion u]

/-- A genuine smooth chart of the original fibre restricts to the actual open subscheme. -/
theorem smoothAt_openImmersion {x : U} (h : SmoothAt q (u x)) : SmoothAt (u ≫ q) x := by
  obtain ⟨A, a, ha, t, ht, hSmooth⟩ := h
  let : IsOpenImmersion a := ha
  obtain ⟨z, _, hz⟩ := Scheme.Pullback.exists_preimage_pullback (f := a) (g := u) t x ht
  let f := pullback.fst a u
  let g := pullback.snd a u
  have h : g ≫ u = f ≫ a := pullback.condition.symm
  have hSmooth' : SmoothOfRelativeDimension 1 (f ≫ a ≫ q) :=
    HasRingHomProperty.comp_of_isOpenImmersion (P := @SmoothOfRelativeDimension 1) f (a ≫ q) hSmooth
  refine ⟨pullback a u, g, inferInstance, z, hz, ?_⟩
  rw [← Category.assoc, h, Category.assoc]
  exact hSmooth'

/-- A genuine nodal chart of the original fibre restricts to the open while
retaining both exact point equations and the ordinary relative node. -/
theorem nodeNeighbourhood_openImmersion {x : U} (c : NodeNeighbourhood q (u x)) :
    Nonempty (NodeNeighbourhood (u ≫ q) x) := by
  let a := c.toCurve
  let n := c.toNode
  let : Etale a := c.curveEtale
  let : Etale n := c.nodeEtale
  let f := pullback.fst a u
  let g := pullback.snd a u
  obtain ⟨t, ht, hx⟩ := Scheme.Pullback.exists_preimage_pullback (f := a) (g := u) c.point x c.curve_point
  refine ⟨{ U := pullback a u
            toCurve := g
            toNode := f ≫ n
            curveEtale := inferInstance
            nodeEtale := inferInstance
            point := t
            curve_point := hx
            origin_point := ?_
            ground_square := ?_ }⟩
  · rw [Scheme.Hom.comp_apply, ht]
    exact c.origin_point
  · rw [← Category.assoc, show g ≫ u = f ≫ a from pullback.condition.symm,
      Category.assoc, Category.assoc]
    exact congrArg (f ≫ ·) c.ground_square

/-- Nodal fibre geometry inherited by any actual open of the same field fibre. -/
theorem atWorstNodal_openImmersion (h : AtWorstNodal q) : AtWorstNodal (u ≫ q) := by
  intro x
  rcases h (u x) with hs | hn
  · exact Or.inl (smoothAt_openImmersion q u hs)
  · obtain ⟨c⟩ := hn
    exact Or.inr (nodeNeighbourhood_openImmersion q u c)

end WP.Geometry.Prestable
