import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPShapeAxialPeriod
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginSharedDecoration

/-! A common physical ideal corner canonically identifies the same positive
peripheral word in the whole original normalized strict shape family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped MatrixGroups UpperHalfPlane
open Set Metric
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.RootedHolonomy.PositiveFrame (project)
open WP.V5.Brownian.BC.Geometry WP.V5.Brownian.BC.Common WP.V5.Brownian.BC.VertexRoot
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Stage1.CuspFourier

namespace WP.V5.Brownian.BC

/-- Two labels and lifts naming the same original ideal corner name the
same literal positive primitive, with no inversion of its orientation. -/
theorem actual_origin_shared_cusp_positive_primitive {Δ : SurfaceGroup} {n : ℕ}
    (S : LabelledCuspGeometry Δ n) (j k : Fin n) (g h : S.lift.group)
    (hPole : originKleinPole (actualOriginLabelledCuspRow S j g) =
      originKleinPole (actualOriginLabelledCuspRow S k h)) :
    g * S.atlas.generator (S.labels j) * g⁻¹ =
      h * S.atlas.generator (S.labels k) * h⁻¹ := by
  let Γ := S.lift.group
  let _ : DiscreteTopology Γ := S.discrete
  let _ : IsCancelSMul Γ ℍ := S.free
  have hj := (actual_origin_shared_cusp_decoration S j k g h hPole).1
  subst k
  let Q := S.atlas.scaling (S.labels j)
  let f := S.atlas.generator (S.labels j)
  let a : Γ := h⁻¹ * g
  let G := (g : SL(2, ℝ))
  let H := (h : SL(2, ℝ))
  have hI : Complex.I ∈ closedBall (0 : ℂ) 1 := by simp
  have hQ := kleinAction_maps_closedDisk (Matrix.SpecialLinearGroup.mapGL ℝ Q) hI
  simp only [actualOriginLabelledCuspRow,originKleinPole_eq_actual_ideal_point,
    mul_inv_rev,Subgroup.coe_inv,inv_inv] at hPole
  have hFix : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (a : SL(2, ℝ)))
      (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q) Complex.I) =
        kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q) Complex.I := by
    have he := congrArg (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ H⁻¹)) hPole
    change kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ H⁻¹)
      (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (G*Q)) Complex.I) =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ H⁻¹)
        (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (H*Q)) Complex.I) at he
    rw [slKleinAction_mul_closed G Q hI,slKleinAction_mul_closed H Q hI,
      ←slKleinAction_mul_closed H⁻¹ G hQ,←slKleinAction_mul_closed H⁻¹ H hQ,
      inv_mul_cancel,map_one,kleinAction_one_closed hQ] at he
    exact he
  obtain ⟨m,hm⟩ := cusp_boundary_fix_is_power Γ f (atlas_generator_primitive Γ S.atlas (S.labels j))
    Q 1 one_ne_zero (atlas_generator_signed_frame Γ S.atlas (S.labels j)) a hFix
  have hG : g = h * f ^ m := calc
    g = h * a := by dsimp only [a]; group
    _ = h * f ^ m := congrArg (h * ·) hm
  change g * f * g⁻¹ = h * f * h⁻¹
  rw [hG,mul_inv_rev]
  calc
    _ = h * (f ^ m * f) * ((f ^ m)⁻¹ * h⁻¹) := by group
    _ = h * (f * f ^ m) * ((f ^ m)⁻¹ * h⁻¹) := by rw [(Commute.refl f).zpow_left m |>.eq]
    _ = _ := by group

namespace FiniteForestGeometry

/-- A shared ideal corner in the exact physical base shape identifies one
fixed peripheral word, hence one holonomy curve in any relative coordinates. -/
theorem actual_finite_shape_translated_words_eq_of_shared_cusp {s : Shape} {x : Coordinates s}
    (hx : StrictAdmissible 0 s x) [Fintype (Vertex (.inl ⟨s, x⟩))]
    (R : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩)
    (j k : Fin (s.numLeaves + 2)) (d e : FreeGroup (LeafIndex s))
    (hBase : originKleinPole (actualFiniteShapeUnitCuspAxialRow R.val j d 1) =
      originKleinPole (actualFiniteShapeUnitCuspAxialRow R.val k e 1)) :
    d * actualFiniteShapePeripheralWord R.val j * d⁻¹ =
      e * actualFiniteShapePeripheralWord R.val k * e⁻¹ := by
  let C := R.val.cusps
  let F := actualFiniteShapeWordEquiv x R.val
  let G := C.lift.equivalence
  let g := G.symm (F d)
  let h := G.symm (F e)
  have hPole : originKleinPole (actualOriginLabelledCuspRow C j g) =
      originKleinPole (actualOriginLabelledCuspRow C k h) := by
    simpa only [actualFiniteShapeUnitCuspAxialRow,actualOriginLabelledCuspRow,mul_one,C,F,G,g,h]
      using hBase
  have he := congrArg G (actual_origin_shared_cusp_positive_primitive C j k g h hPole)
  change G (g * C.atlas.generator (C.labels j) * g⁻¹) =
    G (h * C.atlas.generator (C.labels k) * h⁻¹) at he
  have hGen (a : Fin (s.numLeaves + 2)) :
      G (C.atlas.generator (C.labels a)) = C.peripheral.generator a :=
    Subtype.ext (C.generator_eq a).symm
  simp only [map_mul,map_inv,show G g = F d from G.apply_symm_apply _,
    show G h = F e from G.apply_symm_apply _,hGen j,hGen k] at he
  apply F.injective
  simp only [map_mul,map_inv]
  have hApply (a : Fin (s.numLeaves + 2)) :
      F (actualFiniteShapePeripheralWord R.val a) = C.peripheral.generator a :=
    F.apply_symm_apply _
  rw [hApply j,hApply k]
  exact he

/-- Translating the source ideal corner by the actual cuff word is the
left multiplication of its fixed cusp-lift address. -/
theorem actual_finite_shape_unit_cusp_axial_row_deck {s : Shape} {x : Coordinates s}
    (R : FiniteRealization ⟨s, x⟩) (j : Fin (s.numLeaves + 2))
    (c d : FreeGroup (LeafIndex s)) (V : SL(2, ℝ)) :
    let g := R.cusps.lift.equivalence.symm (actualFiniteShapeWordEquiv x R c)
    actualFiniteShapeUnitCuspAxialRow R j (c*d) V =
      actualFiniteShapeUnitCuspAxialRow R j d ((g⁻¹ : R.cusps.lift.group) * V) := by
  intro g
  simp only [actualFiniteShapeUnitCuspAxialRow,map_mul,mul_inv_rev,Subgroup.coe_mul,
    Subgroup.coe_inv,mul_assoc,g]

/-- A physical closing side whose cusp is the actual cuff translate of
its initial cusp has the literal closing conjugacy at every shape. -/
theorem actual_finite_shape_translated_words_eq_of_period_cusp {s : Shape} {x : Coordinates s}
    (hx : StrictAdmissible 0 s x) [Fintype (Vertex (.inl ⟨s, x⟩))]
    (R : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩)
    (j k : Fin (s.numLeaves + 2)) (c d e : FreeGroup (LeafIndex s))
    (hBase :
      let g := R.val.cusps.lift.equivalence.symm (actualFiniteShapeWordEquiv x R.val c)
      originKleinPole (actualFiniteShapeUnitCuspAxialRow R.val k e 1) =
        kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (g : SL(2, ℝ)))
          (originKleinPole (actualFiniteShapeUnitCuspAxialRow R.val j d 1))) :
    e * actualFiniteShapePeripheralWord R.val k * e⁻¹ =
      c * (d * actualFiniteShapePeripheralWord R.val j * d⁻¹) * c⁻¹ := by
  let g := R.val.cusps.lift.equivalence.symm (actualFiniteShapeWordEquiv x R.val c)
  have he : originKleinPole (actualFiniteShapeUnitCuspAxialRow R.val k e 1) =
      originKleinPole (actualFiniteShapeUnitCuspAxialRow R.val j (c*d) 1) := by
    rw [hBase,actual_finite_shape_unit_cusp_axial_row_deck]
    change _ = originKleinPole (actualFiniteShapeUnitCuspAxialRow R.val j d
      ((↑(g⁻¹) : SL(2, ℝ))*1))
    rw [mul_one,Subgroup.coe_inv]
    rw [show actualFiniteShapeUnitCuspAxialRow R.val j d ((g : SL(2, ℝ))⁻¹) =
      actualFiniteShapeUnitCuspAxialRow R.val j d 1 * (g : SL(2, ℝ))⁻¹ by
      simp only [actualFiniteShapeUnitCuspAxialRow,mul_one]]
    exact (originKleinPole_precompose (g : SL(2, ℝ))
      (actualFiniteShapeUnitCuspAxialRow R.val j d 1)).symm
  rw [actual_finite_shape_translated_words_eq_of_shared_cusp hx R k j e (c*d) he]
  group

end FiniteForestGeometry
end WP.V5.Brownian.BC
