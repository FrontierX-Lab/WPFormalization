import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPShapePeripheralWords
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNCuspJetsFromHolonomy

/-! A fixed physical axial frame reads the pole and unit lower-row jets of
each translated labelled cusp of the original strict finite shape family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Filter
open scoped MatrixGroups UpperHalfPlane Topology
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.RootedHolonomy.PositiveFrame
open WP.V5.Local.BorderedWP.TraceCoordinates WP.V5.Stage1.CuspFourier
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Brownian.BC.Geometry WP.V5.Brownian.BC.Common WP.V5.Brownian.BC.VertexRoot

namespace WP.V5.Brownian.BC.FiniteForestGeometry

private theorem physical_conjugate_word_trace (P A : SL(2, ℝ)) :
    Matrix.trace (P⁻¹*A*P).val = Matrix.trace A.val := by
  rw [Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_mul,Matrix.trace_mul_comm,
    ←Matrix.mul_assoc,←Matrix.SpecialLinearGroup.coe_mul,mul_inv_cancel,
    Matrix.SpecialLinearGroup.coe_one,Matrix.one_mul]

private theorem physical_trace_two_near_real_word
    (B : ℝ → SL(2, ℝ)) (hB : ∀ i j, ContDiffAt ℝ 1 (fun t => B t i j) 0)
    (hPar : ∀ᶠ t in 𝓝 0, |Matrix.trace (B t).val| = 2) :
    ∃ A : ℝ → SL(2, ℝ),
      (∀ i j, ContDiffAt ℝ 1 (fun t => A t i j) 0) ∧
      (∀ t, project (A t) = project (B t)) ∧
      (∀ᶠ t in 𝓝 0, Matrix.trace (A t).val = 2) ∧
      ∀ t, (A t 1 0 = 0 ↔ B t 1 0 = 0) := by
  have hTrace : ContinuousAt (fun t => Matrix.trace (B t).val) 0 := by
    simp only [Matrix.trace_fin_two]
    exact (hB 0 0).continuousAt.add (hB 1 1).continuousAt
  have h0 := hPar.self_of_nhds
  have hTwo (u : ℝ) (hu : |u| = 2) : u = 2 ∨ u = -2 :=
    (abs_eq (by norm_num)).mp hu
  rcases hTwo _ h0 with hp | hn
  · refine ⟨B,hB,fun _ => rfl,?_,fun _ => Iff.rfl⟩
    have hNe : Matrix.trace (B 0).val ≠ -2 := by rw [hp]; norm_num
    filter_upwards [hPar,hTrace.eventually_ne hNe] with t ht hn'
    exact (hTwo _ ht).resolve_right hn'
  · let A (t : ℝ) := -(B t)
    refine ⟨A,?_,?_,?_,?_⟩
    · intro i j
      simpa only [A,Matrix.SpecialLinearGroup.coe_neg,Matrix.neg_apply] using (hB i j).neg
    · intro t
      exact projective_class_neg_eq _
    · have hNe : Matrix.trace (B 0).val ≠ 2 := by rw [hn]; norm_num
      filter_upwards [hPar,hTrace.eventually_ne hNe] with t ht hn'
      rw [show Matrix.trace (A t).val = -Matrix.trace (B t).val by
        rw [show A t = -B t from rfl,Matrix.SpecialLinearGroup.coe_neg,Matrix.trace_neg],
        (hTwo _ ht).resolve_left hn',neg_neg]
    · intro t
      change (-B t) 1 0 = 0 ↔ B t 1 0 = 0
      simp only [Matrix.SpecialLinearGroup.coe_neg,Matrix.neg_apply,neg_eq_zero]

private theorem original_unit_parabolic_lower_left (M : SL(2, ℝ)) :
    (M⁻¹ * unipotent 1 * M) 1 0 = -(M 1 0)^2 := by
  simp [Matrix.SpecialLinearGroup.SL2_inv_expl,unipotent,Matrix.SpecialLinearGroup.coe_mul,
    Matrix.mul_apply,Fin.sum_univ_two]
  ring

set_option maxHeartbeats 1200000 in
-- The translated actual generator and the three dependent shape families have the same word.
/-- Every actual translated unit-width cusp in an original strict shape
has both genuine jets along a smooth log-lambda coordinate curve. -/
theorem actual_finite_shape_translated_unit_cusp_jets {s : Shape} {x : Coordinates s}
    (hx : StrictAdmissible 0 s x)
    [inst : ∀ y : Coordinates s, Fintype (Vertex (.inl ⟨s, y⟩))]
    (R : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩)
    (Y : ℝ → {y : Coordinates s // StrictAdmissible 0 s y})
    (T : ∀ t, ActualFiniteNormalizedRealization ⟨⟨s, (Y t).val⟩, (Y t).property⟩)
    (z : ℝ → Coordinates s) (hz : ContDiffAt ℝ 1 z 0)
    (hZ : ∀ᶠ t in 𝓝 0, z t = bcFiniteForestLogLambdaRatios s (Y t).val)
    (j : Fin (s.numLeaves + 2)) (d : FreeGroup (LeafIndex s)) (V : SL(2, ℝ)) :
    let w := d * actualFiniteShapePeripheralWord R.val j * d⁻¹
    let B (t : ℝ) := V⁻¹ * actualFiniteShapeRelativeWordSL s (z t) w * V
    let M (t : ℝ) :=
      let C := (T t).val.cusps
      let g := C.lift.equivalence.symm (actualFiniteShapeWordEquiv (Y t).val (T t).val d)
      (C.atlas.scaling (C.labels j))⁻¹ * ((g⁻¹ : C.lift.group) : SL(2, ℝ)) * V
    B 0 1 0 ≠ 0 →
    ∃ a b : ℝ,
      HasDerivAt (fun t => actualOriginCuspRowPosition (M t)) a 0 ∧
      HasDerivAt (fun t => actualOriginCuspRowLogScale (M t)) b 0 := by
  intro w B M hB₀
  let D (t : ℝ) := actualFiniteShapeRelativeWordSL s (z t) w
  have hD (i j : Fin 2) : ContDiffAt ℝ 1 (fun t => D t i j) 0 :=
    (contDiff_actual_finite_shape_relative_word_entry s w i j).contDiffAt.comp 0 hz
  have hLift (i j : Fin 2) :
      ContDiffAt ℝ 1 (fun t => (V⁻¹*D t) i j) 0 := by
    simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two]
    exact (contDiffAt_const.mul (hD 0 j)).add (contDiffAt_const.mul (hD 1 j))
  have hB (i j : Fin 2) : ContDiffAt ℝ 1 (fun t => B t i j) 0 := by
    change ContDiffAt ℝ 1 (fun t => (V⁻¹*D t*V) i j) 0
    simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two]
    simpa only [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two] using
      ((hLift i 0).mul contDiffAt_const).add ((hLift i 1).mul contDiffAt_const : _)
  have hPar : ∀ᶠ t in 𝓝 0, |Matrix.trace (B t).val| = 2 := by
    filter_upwards [hZ] with t ht
    change |Matrix.trace (V⁻¹ * actualFiniteShapeRelativeWordSL s (z t) w * V).val| = _
    rw [physical_conjugate_word_trace,ht]
    exact actual_finite_shape_translated_peripheral_word_abs_trace hx (Y t).property R (T t) j d
  have hNorm : ∀ᶠ t in 𝓝 0,
      project (M t) * project (B t) * (project (M t))⁻¹ = project (unipotent 1) := by
    filter_upwards [hZ] with t ht
    let C := (T t).val.cusps
    let g := C.lift.equivalence.symm (actualFiniteShapeWordEquiv (Y t).val (T t).val d)
    let Q := C.atlas.scaling (C.labels j)
    let f := C.atlas.generator (C.labels j)
    let d₀ := (actualFiniteShapeWordEquiv (Y t).val (T t).val d : PSL2)
    have hg : project (g : SL(2, ℝ)) = d₀ := by
      change (QuotientGroup.mk (g : SL(2, ℝ)) : PSL2) = _
      rw [C.lift.projects,C.lift.equivalence.apply_symm_apply]
    have hf : project (f : SL(2, ℝ)) = (C.peripheral.generator j : PSL2) := by
      change (QuotientGroup.mk (f : SL(2, ℝ)) : PSL2) = _
      rw [C.lift.projects,C.generator_eq]
    have hM : project (M t) = (project Q)⁻¹ * d₀⁻¹ * project V := by
      change project (Q⁻¹ * ((g⁻¹ : C.lift.group) : SL(2, ℝ)) * V) = _
      simp only [map_mul,map_inv,Subgroup.coe_inv,hg]
    have hBW : project (B t) =
        (project V)⁻¹ * (d₀ * project (f : SL(2, ℝ)) * d₀⁻¹) * project V := by
      change project (V⁻¹ * actualFiniteShapeRelativeWordSL s (z t) w * V) = _
      rw [ht]
      simp only [map_mul,map_inv]
      rw [actual_finite_shape_translated_peripheral_word_projects hx (Y t).property R (T t) j d,
        hf]
    have hF := atlas_generator_signed_frame C.lift.group C.atlas (C.labels j)
    have hU : project (Q⁻¹ * (f : SL(2, ℝ)) * Q) = project (unipotent 1) := by
      rcases hF with hF | hF
      · rw [show Q⁻¹ * (f : SL(2, ℝ)) * Q = unipotent 1 from hF]
      · rw [show Q⁻¹ * (f : SL(2, ℝ)) * Q = -unipotent 1 from hF]
        exact projective_class_neg_eq _
    rw [hM,hBW,←hU]
    simp only [map_mul,map_inv]
    group
  obtain ⟨A,hA,hEq,hTrace,hSameZero⟩ := physical_trace_two_near_real_word B hB hPar
  have hA₀ : A 0 1 0 ≠ 0 := fun he => hB₀ ((hSameZero 0).mp he)
  have hN : ∀ᶠ t in 𝓝 0,
      project (M t) * project (A t) * (project (M t))⁻¹ = project (unipotent 1) := by
    filter_upwards [hNorm] with t ht
    rwa [hEq]
  have hLower : ∀ᶠ t in 𝓝 0, M t 1 0 ≠ 0 := by
    have hAN := (hA 1 0).continuousAt.eventually_ne hA₀
    filter_upwards [hTrace,hN,hAN] with t ht hn he hM₀
    have hF := actual_origin_parabolic_trace_two_lift_eq (A t) (M t) 1 ht hn
    apply he
    rw [hF,original_unit_parabolic_lower_left,hM₀]
    norm_num
  have hDiff (i j : Fin 2) : DifferentiableAt ℝ (fun t => A t i j) 0 :=
    (hA i j).differentiableAt (by norm_num)
  obtain ⟨ha,hb⟩ := actual_origin_fn_cusp_jets_of_projective_parabolic_curve A M 1 _ _
    one_ne_zero hLower hA₀ hTrace hN (hDiff 0 0).hasDerivAt (hDiff 1 0).hasDerivAt
  exact ⟨_,_,ha,hb⟩

end WP.V5.Brownian.BC.FiniteForestGeometry
