import Papers.WP.Proof.Spectral.Huang.AmbientSource.TruncationArea
import Papers.WP.Proof.Geometry.ActualUniformCusps.Bands

/-! Compactness of the exact common-height truncation in Theorem 5.3
of Huang and J.6, using the same physical cusp frames. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w

namespace WP.V5.AmbientSpectral

open WP.External WP.External.HyperbolicPacking WP.V5.Local
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Task2.CriticalMoving
open WP.Geometry.HyperbolicModel WP.V5.Spectral.UniformCusps
open WP.V5.Spectral.DetectorProof Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  {hc : CompleteAmbient A} (B : SourceBundle A hc) (W : ClassicalWPSource B)
  (g n : ℕ) (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0))

theorem actual_truncation_compact (Y : ℝ) (hY : 1 ≤ Y) :
    IsCompact (truncation A B W g n hs X Y) := by
  let := Representation.metricSpaceFromSpecification (B.group g n hs X) (B.geometry g n hs X)
  let C := (W.typeData g n hs).sourceCusps X
  let := C.discrete
  let := C.free
  let S := (A.model g n X).surface
  let E := WP.V5.Stage1.CoherentLift.sourceIsometry S (hc g n X) C.lift
  let K := C.atlas.core ∪ ⋃ j : Fin C.atlas.count, range (bandMap C j Y)
  have hK : IsCompact K := C.atlas.compact_core.union (isCompact_iUnion (fun j => band_range_compact C j Y))
  have hClosed : IsClosed (truncation A B W g n hs X Y) := by
    simpa only [compl_compl] using (actual_truncation_compl_area A B W g n hs X Y hY).1.isClosed_compl
  apply (hK.image E.continuous).of_isClosed_subset hClosed
  intro x hx
  refine ⟨E.symm x,?_,E.apply_symm_apply x⟩
  by_cases hCore : E.symm x ∈ C.atlas.core
  · exact Or.inl hCore
  right
  have hExt : E.symm x ∈ (univ \ C.atlas.core) := ⟨mem_univ _,hCore⟩
  rw [C.atlas.exterior] at hExt
  obtain ⟨j,q,hq⟩ := mem_iUnion.mp hExt
  let i := C.labels.symm j
  have hi : C.labels i = j := C.labels.apply_symm_apply j
  have hy : 0 < q.val.2 := (C.atlas.height_pos j).trans q.property.2
  have hx_eq : x = S.project (C.atlas.scaling j • Cusps.upperPoint q.val.1 ⟨q.val.2,hy⟩) := by
    have hproj := congrArg E hq
    change E (OrbitSurface.projection C.lift.group
      (C.atlas.scaling j • Cusps.upperPoint q.val.1 ⟨q.val.2,hy⟩)) = E (E.symm x) at hproj
    calc
      x = E (OrbitSurface.projection C.lift.group
          (C.atlas.scaling j • Cusps.upperPoint q.val.1 ⟨q.val.2,hy⟩)) := by
        simpa only [E.apply_symm_apply] using hproj.symm
      _ = _ := WP.V5.Stage1.CoherentLift.sourceIsometry_projection S (hc g n X) C.lift _
  have hyY : q.val.2 ≤ Y := by
    by_contra! hTooHigh
    change ∀ a : Fin n, ∀ u y : ℝ, ∀ h : 0 < y,
      Y < y → B.pointIsometry g n hs X x ≠ fullCuspPoint C a u y h at hx
    apply hx i q.val.1 q.val.2 hy hTooHigh
    rw [hx_eq,B.pointIsometry_projection]
    simp only [fullCuspPoint,hi]
    rfl
  let v : CuspBand C j Y :=
    (⟨q.val.1,q.property.1.1,q.property.1.2.le⟩,
      ⟨q.val.2,q.property.2.le,hyY.trans (le_max_right _ _)⟩)
  exact mem_iUnion.mpr ⟨j,v,hq⟩

end WP.V5.AmbientSpectral
