import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPShapeCuspJets
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNSmoothAxialPeriod

/-! Smooth axial normalization and physical cusp readouts of the same literal
fixed words in the original finite shape. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Filter
open scoped Topology MatrixGroups UpperHalfPlane
open WP.V5.RootedHolonomy.PositiveFrame (project)
open WP.Geometry.HyperbolicModel.Axial (diagonal)
open WP.Geometry.HyperbolicModel.Axial.AxisClassification (unipotent)
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation
open WP.V5.Local.BorderedWP.TraceCoordinates (projective_class_neg_eq)
open WP.V5.Brownian.BC.Geometry WP.V5.Brownian.BC.Common WP.V5.Brownian.BC.VertexRoot
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Stage1.CuspFourier

namespace WP.V5.Brownian.BC.FiniteForestGeometry

/-- The actual unit cusp atlas row at a translated lift of a labelled cusp. -/
def actualFiniteShapeUnitCuspAxialRow {s : Shape} {y : Coordinates s}
    (T : FiniteRealization ⟨s, y⟩) (j : Fin (s.numLeaves + 2)) (d : FreeGroup (LeafIndex s))
    (V : SL(2, ℝ)) : SL(2, ℝ) :=
  let C := T.cusps
  let g := C.lift.equivalence.symm (actualFiniteShapeWordEquiv y T d)
  (C.atlas.scaling (C.labels j))⁻¹ * ((g⁻¹ : C.lift.group) : SL(2, ℝ)) * V

/-- The actual finite shape family transports the normalized positive peripheral
at a translated physical cusp through any finite axial frame. -/
theorem actual_finite_shape_unit_cusp_axial_row_normalizes {s : Shape} {x y : Coordinates s}
    (hx : StrictAdmissible 0 s x) (hy : StrictAdmissible 0 s y)
    [Fintype (Vertex (.inl ⟨s, x⟩))] [Fintype (Vertex (.inl ⟨s, y⟩))]
    (R : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩)
    (T : ActualFiniteNormalizedRealization ⟨⟨s, y⟩, hy⟩)
    (j : Fin (s.numLeaves + 2)) (d : FreeGroup (LeafIndex s)) (V : SL(2, ℝ)) :
    let w := d * actualFiniteShapePeripheralWord R.val j * d⁻¹
    let B := V⁻¹ * actualFiniteShapeRelativeWordSL s (bcFiniteForestLogLambdaRatios s y) w * V
    let M := actualFiniteShapeUnitCuspAxialRow T.val j d V
    project M * project B * (project M)⁻¹ = project (unipotent 1) := by
  intro w B M
  let C := T.val.cusps
  let g := C.lift.equivalence.symm (actualFiniteShapeWordEquiv y T.val d)
  let Q := C.atlas.scaling (C.labels j)
  let f := C.atlas.generator (C.labels j)
  let d₀ := (actualFiniteShapeWordEquiv y T.val d : PSL2)
  have hg : project (g : SL(2, ℝ)) = d₀ := by
    change (QuotientGroup.mk (g : SL(2, ℝ)) : PSL2) = _
    rw [C.lift.projects,C.lift.equivalence.apply_symm_apply]
  have hf : project (f : SL(2, ℝ)) = (C.peripheral.generator j : PSL2) := by
    change (QuotientGroup.mk (f : SL(2, ℝ)) : PSL2) = _
    rw [C.lift.projects,C.generator_eq]
  have hM : project M = (project Q)⁻¹ * d₀⁻¹ * project V := by
    change project (Q⁻¹ * ((g⁻¹ : C.lift.group) : SL(2, ℝ)) * V) = _
    simp only [map_mul,map_inv,Subgroup.coe_inv,hg]
  have hB : project B =
      (project V)⁻¹ * (d₀ * project (f : SL(2, ℝ)) * d₀⁻¹) * project V := by
    change project
      (V⁻¹ * actualFiniteShapeRelativeWordSL s (bcFiniteForestLogLambdaRatios s y) w * V) = _
    simp only [map_mul,map_inv]
    rw [actual_finite_shape_translated_peripheral_word_projects hx hy R T j d,hf]
  have hForm := atlas_generator_signed_frame C.lift.group C.atlas (C.labels j)
  have hU : project (Q⁻¹ * (f : SL(2, ℝ)) * Q) = project (unipotent 1) := by
    rcases hForm with h | h
    · rw [show Q⁻¹ * (f : SL(2, ℝ)) * Q = unipotent 1 from h]
    · rw [show Q⁻¹ * (f : SL(2, ℝ)) * Q = -unipotent 1 from h]
      exact projective_class_neg_eq _
  rw [hM,hB,←hU]
  simp only [map_mul,map_inv]
  group

/-- A fixed actual cuff word of the original strict shape determines a smooth
positive-length axial frame when conjugated to the given physical frame at the
base point. The statement allows either sign of the smooth SL word lift. -/
theorem actual_finite_shape_exists_moving_axial_period (s : Shape)
    (z : ℝ → Coordinates s) (hz : ContDiffAt ℝ 1 z 0)
    (w : FreeGroup (LeafIndex s)) (V : SL(2, ℝ)) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (hBase : project (V⁻¹ * actualFiniteShapeRelativeWordSL s (z 0) w * V) =
      project (diagonal ℓ)) :
    ∃ (E : ℝ → SL(2, ℝ)) (L : ℝ → ℝ),
      E 0 = 1 ∧ L 0 = ℓ ∧ ContDiffAt ℝ 1 L 0 ∧
      (∀ i j, ContDiffAt ℝ 1 (fun t => E t i j) 0) ∧
      (∀ᶠ t in 𝓝 0, 0 < L t ∧
        project ((V * E t)⁻¹ * actualFiniteShapeRelativeWordSL s (z t) w * (V * E t)) =
          project (diagonal (L t))) := by
  let D (t : ℝ) := actualFiniteShapeRelativeWordSL s (z t) w
  let B (t : ℝ) := V⁻¹ * D t * V
  have hD (i j : Fin 2) : ContDiffAt ℝ 1 (fun t => D t i j) 0 :=
    (contDiff_actual_finite_shape_relative_word_entry s w i j).contDiffAt.comp 0 hz
  have hLeft (i j : Fin 2) : ContDiffAt ℝ 1 (fun t => (V⁻¹*D t) i j) 0 := by
    simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two]
    exact (contDiffAt_const.mul (hD 0 j)).add (contDiffAt_const.mul (hD 1 j))
  have hB (i j : Fin 2) : ContDiffAt ℝ 1 (fun t => B t i j) 0 := by
    change ContDiffAt ℝ 1 (fun t => (V⁻¹*D t*V) i j) 0
    simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two]
    simpa only [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two] using
      ((hLeft i 0).mul contDiffAt_const).add ((hLeft i 1).mul contDiffAt_const : _)
  have hSign : B 0 = diagonal ℓ ∨ B 0 = -(diagonal ℓ) :=
    sl2_eq_or_eq_neg_of_projective_eq (diagonal ℓ) (B 0) hBase.symm
  obtain ⟨A,hA₀,hA,hProject⟩ : ∃ A : ℝ → SL(2, ℝ),
      A 0 = diagonal ℓ ∧ (∀ i j, ContDiffAt ℝ 1 (fun t => A t i j) 0) ∧
      (∀ t, project (A t) = project (B t)) := by
    rcases hSign with h | h
    · exact ⟨B,h,hB,fun _ => rfl⟩
    · refine ⟨fun t => -B t,by simp [h],?_,fun t => projective_class_neg_eq (B t)⟩
      intro i j
      simpa only [Matrix.SpecialLinearGroup.coe_neg,Matrix.neg_apply] using (hB i j).neg
  obtain ⟨E,L,hE₀,hL₀,hL,hE,hAx⟩ := actual_origin_fn_exists_smooth_axial_period A ℓ hℓ hA₀ hA
  refine ⟨E,L,hE₀,hL₀,hL,hE,?_⟩
  filter_upwards [hAx] with t ht
  refine ⟨ht.1,?_⟩
  change project ((V * E t)⁻¹ * D t * (V * E t)) = _
  rw [show (V * E t)⁻¹ * D t * (V * E t) = (E t)⁻¹ * B t * E t by
    simp only [B,mul_inv_rev,mul_assoc],map_mul,map_mul,←hProject,ht.2]
  simp only [map_mul,map_inv]
  group

set_option maxHeartbeats 1200000 in
-- The normalized realization must agree on the two dependent shape paths.
/-- The literal translated unit cusp has its pole and log-scale jets in the
moving physical frame of the actual cuff. Its normalized deck generator
remains the same positive unit unipotent throughout the deformation. -/
theorem actual_finite_shape_unit_cusp_jets_in_moving_axial_frame {s : Shape} {x : Coordinates s}
    (hx : StrictAdmissible 0 s x)
    [inst : ∀ y : Coordinates s, Fintype (Vertex (.inl ⟨s, y⟩))]
    (R : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩)
    (Y : ℝ → {y : Coordinates s // StrictAdmissible 0 s y})
    (T : ∀ t, ActualFiniteNormalizedRealization ⟨⟨s, (Y t).val⟩, (Y t).property⟩)
    (z : ℝ → Coordinates s) (hz : ContDiffAt ℝ 1 z 0)
    (hZ : ∀ᶠ t in 𝓝 0, z t = bcFiniteForestLogLambdaRatios s (Y t).val)
    (j : Fin (s.numLeaves + 2)) (d : FreeGroup (LeafIndex s))
    (V : SL(2, ℝ)) (E : ℝ → SL(2, ℝ))
    (hE₀ : E 0 = 1) (hE : ∀ i k, ContDiffAt ℝ 1 (fun t => E t i k) 0) :
    let w := d * actualFiniteShapePeripheralWord R.val j * d⁻¹
    let B (t : ℝ) := V⁻¹ * actualFiniteShapeRelativeWordSL s (z t) w * V
    let M (t : ℝ) := actualFiniteShapeUnitCuspAxialRow (T t).val j d (V * E t)
    B 0 1 0 ≠ 0 →
    actualOriginCuspRowPosition (M 0) ≠ 0 →
    ∃ a b : ℝ,
      (∀ᶠ t in 𝓝 0, M t 1 0 ≠ 0) ∧
      HasDerivAt (fun t => actualOriginCuspRowPosition (M t)) a 0 ∧
      HasDerivAt (fun t => actualOriginCuspRowLogScale (M t)) b 0 ∧
      ∀ᶠ t in 𝓝 0, project (M t) *
        project ((V * E t)⁻¹ * actualFiniteShapeRelativeWordSL s (z t) w * (V * E t)) *
        (project (M t))⁻¹ = project (unipotent 1) := by
  intro w B M hB₀ hM₀
  let A (t : ℝ) := actualFiniteShapeUnitCuspAxialRow (T t).val j d V
  have hM (t : ℝ) : M t = A t * E t := by
    simp only [M,A,actualFiniteShapeUnitCuspAxialRow,mul_assoc]
  have hA₀ : actualOriginCuspRowPosition (A 0) ≠ 0 := by
    simpa only [hM,hE₀,mul_one] using hM₀
  obtain ⟨a,b,ha,hb⟩ := actual_finite_shape_translated_unit_cusp_jets hx R Y T z hz hZ j d V hB₀
  have hA : ∀ᶠ t in 𝓝 0, A t 1 0 ≠ 0 := by
    have hN := ha.continuousAt.eventually_ne hA₀
    filter_upwards [hN] with t ht he
    apply ht
    change -(A t 1 1 / A t 1 0) = 0
    rw [he,div_zero,neg_zero]
  obtain ⟨a',b',ha',hb'⟩ := actual_origin_fn_cusp_jets_in_moving_frame A E a b hA ha hb
    (fun i k => (hE i k).differentiableAt (by norm_num)) hE₀
  have hP : HasDerivAt (fun t => actualOriginCuspRowPosition (M t)) a' 0 := by
    simpa only [hM] using ha'
  refine ⟨a',b',?_,hP,?_,?_⟩
  · filter_upwards [hP.continuousAt.eventually_ne hM₀] with t ht he
    apply ht
    change -(M t 1 1 / M t 1 0) = 0
    rw [he,div_zero,neg_zero]
  · simpa only [hM] using hb'
  · filter_upwards [hZ] with t ht
    rw [ht]
    exact actual_finite_shape_unit_cusp_axial_row_normalizes hx (Y t).property R (T t) j d (V * E t)

end WP.V5.Brownian.BC.FiniteForestGeometry
