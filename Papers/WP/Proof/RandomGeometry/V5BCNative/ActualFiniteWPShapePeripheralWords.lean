import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPCommonMarkedFamily
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPShapeWordRegularity

/-! The actual normalized finite family carries every marked positive
primitive cusp by a fixed ordinary free-group word. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped MatrixGroups UpperHalfPlane
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation
open WP.V5.RootedHolonomy.PositiveFrame (project)
open WP.Geometry.HyperbolicCusps
open WP.V5.Brownian.BC.Geometry WP.V5.Brownian.BC.Common WP.V5.Brownian.BC.VertexRoot
open WP.V5.Local.BorderedWP.TraceCoordinates WP.V5.Stage1.CuspFourier

namespace WP.V5.Brownian.BC.FiniteForestGeometry

/-- Choosing the actual word of a cusp in one normalized realization
fixes its word throughout the whole original finite shape. -/
def actualFiniteShapePeripheralWord {s : Shape} {x : Coordinates s}
    (R : FiniteRealization ⟨s, x⟩) (j : Fin (s.numLeaves + 2)) : FreeGroup (LeafIndex s) :=
  (actualFiniteShapeWordEquiv x R).symm (R.cusps.peripheral.generator j)

/-- The same original fixed word projects to the genuine positively
oriented marked peripheral in every normalized strict shape realization. -/
theorem actual_finite_shape_peripheral_word_projects {s : Shape} {x y : Coordinates s}
    (hx : StrictAdmissible 0 s x) (hy : StrictAdmissible 0 s y)
    [Fintype (Vertex (.inl ⟨s, x⟩))] [Fintype (Vertex (.inl ⟨s, y⟩))]
    (R : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩)
    (T : ActualFiniteNormalizedRealization ⟨⟨s, y⟩, hy⟩) (j : Fin (s.numLeaves + 2)) :
    project (actualFiniteShapeRelativeWordSL s (bcFiniteForestLogLambdaRatios s y)
      (actualFiniteShapePeripheralWord R.val j)) = (T.val.cusps.peripheral.generator j : PSL2) := by
  rw [actual_finite_shape_relative_word_projects s y hy T.val]
  exact congrArg Subtype.val
    (actual_finite_common_shape_deck_change_peripherals hx hy R T j)

/-- Translating the physical cusp by a fixed lifted word keeps the
normalized frame and names the literal conjugate peripheral. -/
theorem actual_finite_shape_translated_peripheral_word_projects {s : Shape}
    {x y : Coordinates s} (hx : StrictAdmissible 0 s x) (hy : StrictAdmissible 0 s y)
    [Fintype (Vertex (.inl ⟨s, x⟩))] [Fintype (Vertex (.inl ⟨s, y⟩))]
    (R : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩)
    (T : ActualFiniteNormalizedRealization ⟨⟨s, y⟩, hy⟩)
    (j : Fin (s.numLeaves + 2)) (d : FreeGroup (LeafIndex s)) :
    let z := bcFiniteForestLogLambdaRatios s y
    let g := actualFiniteShapeWordEquiv y T.val d
    project (actualFiniteShapeRelativeWordSL s z
      (d * actualFiniteShapePeripheralWord R.val j * d⁻¹)) =
      (g : PSL2) * (T.val.cusps.peripheral.generator j : PSL2) * (g : PSL2)⁻¹ := by
  intro z g
  let w := actualFiniteShapePeripheralWord R.val j
  have h := actual_finite_common_shape_deck_change_peripherals hx hy R T j
  change actualFiniteShapeWordEquiv y T.val w = T.val.cusps.peripheral.generator j at h
  rw [actual_finite_shape_relative_word_projects s y hy T.val]
  change ((actualFiniteShapeWordEquiv y T.val (d*w*d⁻¹)) : PSL2) = _
  simp only [map_mul,map_inv,h,Subgroup.coe_mul,Subgroup.coe_inv,g]

/-- Every literal smoothly varying finite parabolic cusp word has the
actual absolute trace two, including each fixed translated lift. -/
theorem actual_finite_shape_translated_peripheral_word_abs_trace {s : Shape}
    {x y : Coordinates s} (hx : StrictAdmissible 0 s x) (hy : StrictAdmissible 0 s y)
    [Fintype (Vertex (.inl ⟨s, x⟩))] [Fintype (Vertex (.inl ⟨s, y⟩))]
    (R : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩)
    (T : ActualFiniteNormalizedRealization ⟨⟨s, y⟩, hy⟩)
    (j : Fin (s.numLeaves + 2)) (d : FreeGroup (LeafIndex s)) :
    let z := bcFiniteForestLogLambdaRatios s y
    let A := actualFiniteShapeRelativeWordSL s z (d * actualFiniteShapePeripheralWord R.val j * d⁻¹)
    |Matrix.trace A.val| = 2 := by
  intro z A
  let C := T.val.cusps
  let f := C.atlas.generator (C.labels j)
  let δ := C.lift.equivalence.symm (actualFiniteShapeWordEquiv y T.val d)
  let D := (δ : SL(2, ℝ))
  let M := D*(f : SL(2, ℝ))*D⁻¹
  have hδ : project D = (actualFiniteShapeWordEquiv y T.val d : PSL2) := by
    change (QuotientGroup.mk (δ : SL(2, ℝ)) : PSL2) = _
    rw [C.lift.projects,C.lift.equivalence.apply_symm_apply]
  have hf : project (f : SL(2, ℝ)) = (C.peripheral.generator j : PSL2) := by
    change (QuotientGroup.mk (f : SL(2, ℝ)) : PSL2) = _
    rw [C.lift.projects,C.generator_eq]
  have hM : project M = project A := by
    rw [actual_finite_shape_translated_peripheral_word_projects hx hy R T j d]
    simp only [M,map_mul,map_inv,hδ,hf]
    rfl
  have hPrim := atlas_generator_primitive C.lift.group C.atlas (C.labels j)
  have hTrace : |Matrix.trace (f : SL(2, ℝ)).val| = 2 := hPrim.2.1
  have hMTrace : Matrix.trace M.val = Matrix.trace (f : SL(2, ℝ)).val := by
    dsimp only [M]
    rw [Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_mul,Matrix.trace_mul_comm,
      ←Matrix.mul_assoc,←Matrix.SpecialLinearGroup.coe_mul,inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one,Matrix.one_mul]
  have hA : A = M ∨ A = -M := sl_mk_eq_sign A M hM.symm
  rcases hA with hA | hA
  · rwa [hA,hMTrace]
  · rwa [hA,Matrix.SpecialLinearGroup.coe_neg,Matrix.trace_neg,abs_neg,hMTrace]

end WP.V5.Brownian.BC.FiniteForestGeometry
