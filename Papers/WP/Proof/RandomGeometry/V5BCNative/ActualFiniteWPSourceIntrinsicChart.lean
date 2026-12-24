import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPSourceIntrinsicContraction
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPFNIntrinsicInverse
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPShapeCenteredChart

/-! One fixed measured WP reference chart gives the exact intrinsic local
inverse at every strict point of the same original finite shape. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.Statements WP.V5.Brownian.BC.Geometry

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common VertexRoot FiniteForestCoding OpeningHead

local notation "Flat(" s ")" => ((Fin 2 × Fin (BinaryTree.numNodes s)) → ℝ)
local notation "I(" s ")" => Fin (pantsDimension 0 (BinaryTree.numLeaves s + 2))

set_option maxHeartbeats 1300000 in
-- The exact change of deck basis keeps every original marked FN sample word fixed.
/-- The same fixed original WP marking has a strictly invertible FN
readout with its physical signed cuff contractions throughout a strict shape. -/
theorem exists_actual_finite_wp_source_intrinsic_chart {s : Shape} {x : Coordinates s}
    (hx : StrictAdmissible 0 s x)
    (R : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩) (hN : 2 ≤ s.numLeaves)
    {A : CofiniteSurfaceGroup} {P : PeripheralSystem A.val (s.numLeaves + 2)}
    (E : Deck A.val ≃* Deck (openingOldReference R.val).val)
    (ρ : MarkedRepresentation P) (hE : ∀ d, ρ.val.hom d = (E d : PSL2))
    {D : ReferencePants A P 0} (C : ClassicalFNCoordinates D) :
    let L := actualFiniteWPLogPairFlat s
    ∃ (F : ClassicalFNCoordinates D) (f : Coordinates s → FNCoordinateSpace 0 (s.numLeaves + 2)),
      markedFNMeasure F = markedFNMeasure C ∧
      ∀ (y : Coordinates s) (hy : StrictAdmissible 0 s y)
        (S : ActualFiniteNormalizedRealization ⟨⟨s, y⟩, hy⟩),
        let Z := bcFiniteForestLogLambdaRatios s y
        (F.chart (toMarkedClass (actualFiniteWPSourceFixedMarkedShape hx hy R S E ρ hE))).val =
          f Z ∧
        ∃ (H : OpenPartialHomeomorph Flat(s) (FNCoordinateSpace 0 (s.numLeaves + 2)))
          (G : Flat(s) ≃L[ℝ] FNCoordinateSpace 0 (s.numLeaves + 2))
          (V : I(s) → Flat(s)) (ε : I(s) → ℝ),
          (H : Flat(s) → FNCoordinateSpace 0 (s.numLeaves + 2)) = f ∘ L.symm ∧
          L Z ∈ H.source ∧ f Z ∈ H.target ∧
          HasStrictFDerivAt H (G : Flat(s) →L[ℝ] FNCoordinateSpace 0 (s.numLeaves + 2)) (L Z) ∧
          HasStrictFDerivAt H.symm
            (G.symm : FNCoordinateSpace 0 (s.numLeaves + 2) →L[ℝ] Flat(s)) (f Z) ∧
          (∀ i, (ε i = 1 ∨ ε i = -1) ∧ G (V i) = (0,Pi.single i 1)) ∧
          ∀ i v, (actualOriginLogLambdaMatrix (Fin s.numNodes)).toBilin' (V i) v =
            -ε i * (G v).1 i := by
  intro L
  let M (y : Coordinates s) (hy : StrictAdmissible 0 s y)
      (S : ActualFiniteNormalizedRealization ⟨⟨s, y⟩, hy⟩) :=
    actualFiniteWPSourceFixedMarkedShape hx hy R S E ρ hE
  obtain ⟨F,w,r,hμ,hChart⟩ := actual_finite_common_shape_centered_fn_readout_of_fixed_marking hx R
    E M (fun _ hy S d => actual_finite_wp_source_fixed_marked_shape_hom hx hy R S E ρ hE d) C
  let f := actualFiniteShapeCenteredFN w r
  refine ⟨F,f,hμ,fun y hy S => ⟨(hChart y hy S).1,?_⟩⟩
  let Z := bcFiniteForestLogLambdaRatios s y
  let B := fderiv ℝ f Z
  have hB : HasStrictFDerivAt f B Z := (hChart y hy S).2
  let E₀ := actualFiniteShapeWordEquiv x R.val
  let E₁ := actualFiniteShapeWordEquiv y S.val
  let J := E.trans (E₀.symm.trans E₁)
  let σ := M y hy S
  have hJ (d : Deck A.val) : σ.val.hom d = (J d : PSL2) := rfl
  have hRead (z : Coordinates s) (hz : StrictAdmissible 0 s z)
      (T : ActualFiniteNormalizedRealization ⟨⟨s, z⟩, hz⟩) :
      (F.chart (toMarkedClass (actualFiniteWPSourceFixedMarkedShape hy hz S T J σ hJ))).val =
        f (bcFiniteForestLogLambdaRatios s z) := by
    have hEq : toMarkedClass (actualFiniteWPSourceFixedMarkedShape hy hz S T J σ hJ) =
        toMarkedClass (M z hz T) := by
      apply Quot.sound
      refine ⟨1,fun d => ?_⟩
      simp only [inv_one,one_mul,mul_one]
      rw [actual_finite_wp_source_fixed_marked_shape_hom]
      change (actualFiniteCommonShapeRepresentation x z R.val T.val).hom (E d) =
        (actualFiniteCommonShapeRepresentation y z S.val T.val).hom (J d)
      let v := E₀.symm (E d)
      rw [←show E₀ v = E d from E₀.apply_symm_apply _,show J d = E₁ v from rfl]
      rw [actual_finite_common_shape_representation_word x z R.val T.val,
        actual_finite_common_shape_representation_word y z S.val T.val]
    rw [hEq]
    exact (hChart z hz T).1
  have hC (i : I(s)) :=
    actual_finite_wp_source_intrinsic_fn_cuff_contraction hy S J σ hN hJ F f hRead hB i
  exact exists_actual_finite_wp_fn_local_inverse_of_contractions s f Z B hB hC

end WP.V5.Brownian.BC.FiniteForestGeometry
