import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteDevelopingRealization
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteOriginFullArcs
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteOriginUnitCusp

/-! The original finite BC realization, with the original ordered leaf
folds and the origin horocycle at its literal physical length one. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped MatrixGroups UpperHalfPlane BigOperators

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common VertexRoot OriginLevelDictionary WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP.TraceCoordinates
open WP.V5.Task2.CriticalMoving.Cusps
open WP.Geometry.HyperbolicModel.Axial

private theorem actual_finite_origin_width_le_scale (t : StrictFiniteTree 0)
    [Fintype (Vertex (.inl t.val))] (v : Vertex (.inl t.val)) (j : Fin 3)
    (hj : j ≠ 2 ∨ ¬IsLeaf (.inl t.val) v) :
    finiteRawOriginCornerWidth v j ≤ finiteOriginScale t.val := by
  have hL : finiteRawOriginCornerWidth v j ≤ vertexOriginLength (.inl t.val) v := by
    by_cases h : IsLeaf (.inl t.val) v
    · rw [finite_raw_origin_leaf_sum t.val v h]
      fin_cases j
      · exact le_add_of_nonneg_right (finite_raw_origin_corner_width_pos t v 1).le
      · exact le_add_of_nonneg_left (finite_raw_origin_corner_width_pos t v 0).le
      · exact (hj.elim (fun he => he rfl) (fun he => he h)).elim
    · rw [finite_raw_origin_cubic_sum t v h]
      have h₀ := (finite_raw_origin_corner_width_pos t v 0).le
      have h₁ := (finite_raw_origin_corner_width_pos t v 1).le
      have h₂ := (finite_raw_origin_corner_width_pos t v 2).le
      fin_cases j
      · change finiteRawOriginCornerWidth v 0 ≤ _
        linarith only [h₁,h₂]
      · change finiteRawOriginCornerWidth v 1 ≤ _
        linarith only [h₀,h₂]
      · change finiteRawOriginCornerWidth v 2 ≤ _
        linarith only [h₀,h₁]
  exact hL.trans (Finset.single_le_sum
    (f := fun w => vertexOriginLength (.inl t.val) w)
    (fun w _ => (finite_origin_vertex_width_pos t w).le) (Finset.mem_univ v))

private theorem period_one_image_closed_interval {α : Type} (f : ℝ → α)
    (h : Periodic f 1) : f '' Icc 0 1 = range f := by
  apply Subset.antisymm
  · rintro _ ⟨x,_,rfl⟩
    exact mem_range_self x
  · rintro _ ⟨x,rfl⟩
    refine ⟨Int.fract x,⟨Int.fract_nonneg x,(Int.fract_lt_one x).le⟩,?_⟩
    simpa only [Int.fract, mul_one] using h.sub_int_mul_eq (x := x) ⌊x⌋

private theorem finite_origin_atlas_period_one {Γ : SurfaceGroup} {n : ℕ}
    (C : LabelledCuspGeometry Γ n) (i : Fin n) :
    Periodic (fun x => projection Γ ((QuotientGroup.mk (C.atlas.scaling (C.labels i)) : PSL2) •
      finiteOriginHorizontal 1 zero_lt_one x)) 1 := by
  intro x
  have h := C.atlas.periodOne (C.labels i) x ⟨1,zero_lt_one⟩
  have h' := congrArg (liftForward Γ C.lift) h
  have hz (r : ℝ) : upperPoint r ⟨1,zero_lt_one⟩ =
      finiteOriginHorizontal 1 zero_lt_one r := by
    apply UpperHalfPlane.ext_re_im <;> simp [upperPoint,finiteOriginHorizontal]
  simpa only [horocyclePoint,hz,liftForward_projection,mk_smul] using h'

theorem actual_finite_origin_horocycle_normalization (t : StrictFiniteTree 0)
    [Fintype (Vertex (.inl t.val))] (D : DevelopingRealization (.inl t.val))
    (C : LabelledCuspGeometry (actualGroup D.atlas D.holonomy) (t.val.1.numLeaves + 2))
    (hC : C.atlas.scaling (C.labels (Fin.last (t.val.1.numLeaves + 1))) =
      finiteOriginUnitRootFrameSL t) :
    D.isometry '' finiteOriginHorocycle t.val D.regular.metric =
      cuspUnitHorocycle C (Fin.last (t.val.1.numLeaves + 1)) := by
  let S := finiteOriginScale t.val
  have hS : 0 < S := actual_finiteOriginScale_positive t
  let F := finiteRawOriginCornerFrame D.atlas (rootVertex (.inl t.val)) 0
  let Γ := actualGroup D.atlas D.holonomy
  let U := finiteOriginUnitRootFrameSL t
  let i := Fin.last (t.val.1.numLeaves + 1)
  have hI : D.isometry '' finiteOriginHorocycle t.val D.regular.metric =
      finiteOriginObservedInterval D F S hS 0 S := by
    unfold finiteOriginHorocycle
    rw [image_iUnion]
    calc
      _ = ⋃ v, finiteOriginObservedPiece D v S hS :=
        iUnion_congr fun v => actual_finite_origin_piece_arc_readout t D v S hS
          (fun j hj => actual_finite_origin_width_le_scale t v j hj)
      _ = _ := actual_finite_origin_all_arcs D S hS
  rw [hI]
  let f (x : ℝ) :=
    projection Γ ((QuotientGroup.mk U : PSL2) • finiteOriginHorizontal 1 zero_lt_one x)
  have hf : Periodic f 1 := by
    simpa only [f,i,U,hC] using finite_origin_atlas_period_one C i
  have hR : cuspUnitHorocycle C i = f '' Icc 0 1 := by
    rw [period_one_image_closed_interval f hf]
    simp only [cuspUnitHorocycle,i,hC]
    rfl
  have hF (x : ℝ) : f x = finiteOriginObservedPoint D F S hS (S*x) := by
    have he : (QuotientGroup.mk U : PSL2) =
        F * (QuotientGroup.mk (diagonal (Real.log S)) : PSL2) := by
      dsimp only [U]
      rw [finiteOriginUnitRootFrameSL,QuotientGroup.mk_mul,
        finite_origin_raw_root_frame_projects]
    unfold f finiteOriginObservedPoint
    rw [he,mul_smul,mk_smul,diagonal_smul]
    congr 2
    apply UpperHalfPlane.ext_re_im
    · rw [UpperHalfPlane.pos_real_re]
      change Real.exp (Real.log S)*x = S*x
      rw [Real.exp_log hS]
    · rw [UpperHalfPlane.pos_real_im]
      change Real.exp (Real.log S)*1 = S
      rw [Real.exp_log hS,mul_one]
  change _ = cuspUnitHorocycle C i
  rw [hR]
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    have hEq : S * (x / S) = x := by field_simp [hS.ne']
    refine ⟨x/S,⟨div_nonneg hx.1 hS.le,?_⟩,?_⟩
    · exact (div_le_one₀ hS).mpr hx.2
    · rw [hF,hEq]
  · rintro ⟨x,hx,rfl⟩
    refine ⟨S*x,⟨mul_nonneg hS.le hx.1,?_⟩,(hF x).symm⟩
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hx.2 hS.le

/-- Realize every strict finite cell in its actual fixed BC geometry. -/
theorem exists_actual_finite_BC_realization (t : StrictFiniteTree 0) :
    Nonempty (FiniteRealization t.val) := by
  obtain ⟨D⟩ := exists_actual_finite_developing_realization t
  let hF : Finite (Vertex (.inl t.val)) := inferInstance
  let := hF
  let := Fintype.ofFinite (Vertex (.inl t.val))
  obtain ⟨C,hLeaf,hC⟩ := exists_actual_finite_unit_origin_labelled_cusps t D
  refine ⟨⟨D,hF,actualFiniteVertex_card t.val,C,actualFiniteRootLeafLabels t.val,
    actualFiniteRootLeafLabels_zero t.val,hLeaf,?_⟩⟩
  exact actual_finite_origin_horocycle_normalization t D C hC

/-- The actual finite geometric source for the original Brownian coding. -/
def actualClassicalFiniteGeometrySource : ClassicalFiniteGeometrySource :=
  ⟨fun t => Classical.choice (exists_actual_finite_BC_realization t)⟩

end WP.V5.Brownian.BC.FiniteForestGeometry
