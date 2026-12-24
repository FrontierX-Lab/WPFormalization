import Papers.WP.Proof.Geometry.ActualStandardCuspTailAvoidance
import Papers.WP.Proof.Geometry.ActualFiniteCutCuspClasses

/-! A sufficiently short multicurve cannot remove any portion of a
standard deep cusp tail from the cut piece carrying that cusp. -/
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.Geometry.HyperbolicModel.FiniteCut

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (F : Finset (Classes.Primitive Γ)) (o : ℍ) (ho : o ∈ cutOpen Γ F)

include ho in
/-- The original physical tail lies in the actual open cut component
carrying its primitive parabolic class. The only length bound is on the
original multicurve. The quarter-area anchor in §14a uses `Y = 4`. -/
theorem actual_standardCuspTail_inside_short_cut
    (a : primitiveParabolics (pieceGroup Γ F o))
    (P : SL(2, ℝ)) (hP : inFrame P a.val = unipotent 1 ∨ inFrame P a.val = -unipotent 1)
    (Y : ℝ) (hY : 0 < Y)
    (hShort : ∀ c ∈ F, Classes.length Γ c ≤ 2 * Real.log Y) :
    actualStandardCuspTail Γ P Y ⊆ ambientComponentImage Γ F o := by
  let b := promotePieceParabolic Γ F o ho a
  have hPb : inFrame P b.val = unipotent 1 ∨ inFrame P b.val = -unipotent 1 := hP
  let D : Set ℍ := (fun z : ℍ => P • z) '' {z : ℍ | Y < z.im}
  have hImage : OrbitSurface.projection Γ '' D = actualStandardCuspTail Γ P Y :=
    (actualStandardCuspTail_eq_horoball Γ P b.val hPb Y hY).symm
  let e := Real.arsinh (1 / (2 * Y))
  have he : 0 < e := Real.arsinh_pos_iff.mpr (by positivity)
  have hDE : displacementRegion (a.val : SL(2, ℝ)) e = D := by
    rw [displacementRegion_horoball P a.val 1 e he hP]
    congr 1
    ext z
    change |(1 : ℝ)| / (2 * Real.sinh e) < z.im ↔ Y < z.im
    have heq : |(1 : ℝ)| / (2 * Real.sinh e) = Y := by
      dsimp only [e]
      rw [abs_one, Real.sinh_arsinh]
      field_simp [hY.ne']
    rw [heq]
  have hPre : IsPreconnected D := hDE ▸ parabolic_displacement_preconnected
    P a.val 1 e one_ne_zero he hP
  have hOpen : D ⊆ cutOpen Γ F := by
    intro x hx hxCut
    rcases hxCut with ⟨c, hc, hcX⟩
    let u := Classes.representative Γ c
    have hA : u.period ≤ 2 * Real.log Y := hShort c hc
    have hDis := actual_short_primitive_disjoint_standardCuspTail
      Γ P b.val hPb b.property Y hY u hA
    exact Set.disjoint_left.mp hDis hcX (hImage ▸ mem_image_of_mem _ hx)
  let e' := finiteCutCuspDepth Γ F o ho
  have he' : 0 < e' := finiteCutCuspDepth_pos Γ F o ho
  let Z := max Y (|(1 : ℝ)| / (2 * Real.sinh e')) + 1
  have hZY : Y < Z := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  have hZe' : |(1 : ℝ)| / (2 * Real.sinh e') < Z :=
    lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  let z : ℍ := ⟨⟨0, Z⟩, hY.trans hZY⟩
  have hzD : P • z ∈ D := ⟨z, hZY, rfl⟩
  have hzCut : P • z ∈ cutComponent Γ F o := by
    apply (finiteCutCuspRegion_inside Γ F o ho a.val a.property.1 a.property.2.1).2
    rw [displacementRegion_horoball P a.val 1 e' he' hP]
    exact ⟨z, hZe', rfl⟩
  have hSub : D ⊆ cutComponent Γ F o := by
    have h := hPre.subset_connectedComponentIn hzD hOpen
    change D ⊆ cutComponent Γ F (P • z) at h
    rwa [← cutComponent_eq_of_mem Γ F o (P • z) hzCut] at h
  rw [← hImage]
  exact image_mono hSub

end WP.Geometry.HyperbolicModel.FiniteCut
