import Papers.WP.Proof.Topology.PlanarDiskCollarGerm
import Papers.WP.Proof.Topology.PlanarPuncturedDisk

/-! Change the prescribed disk germ inside an actual outer Jordan disk,
with exact agreement on the exterior. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Metric
open scoped Topology

namespace WP.Topology.RelativeDiskGermChange

open WP.External.ShortLoopStraighteningGeometry
open WP.External.ShortComplementaryRegionGeometry
open PuncturedDisk (diskImageHomeomorph disk_interior_iff disk_norm_le)
open PlanarRelativeJordanChange PlanarDiskCollarGerm

/-- Replace a homeomorphism on one actual closed carrier, using the exact
same boundary values and the same exterior map. -/
theorem replace_on_closed_carrier {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (H : X ≃ₜ Y) {S : Set X} {T : Set Y} (hS : IsClosed S) (hT : IsClosed T)
    (hST : H '' S = T) (G : S ≃ₜ T)
    (hB : ∀ x : S, x.val ∈ frontier S → (G x).val = H x.val) :
    ∃ F : X ≃ₜ Y, (∀ x : S, F x.val = (G x).val) ∧ EqOn F H (interior S)ᶜ := by
  let A (i : Bool) : Set X := if i then (interior S)ᶜ else S
  let B (i : Bool) : Set Y := if i then (interior T)ᶜ else T
  have hImage : H '' interior S = interior T := by rw [H.image_interior,hST]
  have hEq (x : X) : x ∈ (interior S)ᶜ ↔ H x ∈ (interior T)ᶜ := by
    change x ∉ interior S ↔ H x ∉ interior T
    rw [← hImage,H.injective.mem_set_image]
  let e : (i : Bool) → A i ≃ₜ B i
    | false => G
    | true => H.subtype hEq
  have hClosedX (i : Bool) : IsClosed (A i) := by
    cases i
    · exact hS
    · exact isOpen_interior.isClosed_compl
  have hClosedY (i : Bool) : IsClosed (B i) := by
    cases i
    · exact hT
    · exact isOpen_interior.isClosed_compl
  have hCX : (⋃ i,A i) = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ interior S
    · exact mem_iUnion.mpr ⟨false,interior_subset hx⟩
    · exact mem_iUnion.mpr ⟨true,hx⟩
  have hCY : (⋃ i,B i) = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ interior T
    · exact mem_iUnion.mpr ⟨false,interior_subset hx⟩
    · exact mem_iUnion.mpr ⟨true,hx⟩
  have hCross (x : X) (hi : x ∈ S) (hj : x ∉ interior S) :
      (G ⟨x,hi⟩).val = H x := hB ⟨x,hi⟩ ⟨subset_closure hi,hj⟩
  have hCross' (y : Y) (hi : y ∈ T) (hj : y ∉ interior T) :
      (G.symm ⟨y,hi⟩).val = H.symm y := by
    have hx : H.symm y ∈ S := by
      obtain ⟨x,hx,hxy⟩ := hST.symm ▸ hi
      rwa [←hxy,H.symm_apply_apply]
    have hx' : H.symm y ∉ interior S := (hEq (H.symm y)).mpr (by rwa [H.apply_symm_apply])
    have hG : G ⟨H.symm y,hx⟩ = ⟨y,hi⟩ := Subtype.ext
      ((hCross (H.symm y) hx hx').trans (H.apply_symm_apply y))
    exact (congrArg Subtype.val (G.symm_apply_eq.mpr hG.symm))
  obtain ⟨F,hF⟩ := glue_closed_homeomorphs A B hClosedX hClosedY hCX hCY e
    (fun i j x hi hj => by
      cases i <;> cases j
      · rfl
      · exact hCross x hi hj
      · exact (hCross x hj hi).symm
      · rfl)
    (fun i j y hi hj => by
      cases i <;> cases j
      · rfl
      · exact hCross' y hi hj
      · exact (hCross' y hj hi).symm
      · rfl)
  exact ⟨F,fun x => hF false x,fun x hx => hF true ⟨x,hx⟩⟩

/-- A homeomorphism supported in the original outer disk identifies
the exact inner germs of the two given parameterized disks, up to the
chosen real reflection on their original parameter disks. -/
theorem relative_disk_germ {f g o : ClosedLoop ℂ}
    (D : DiskBoundedBy f) (E : DiskBoundedBy g) (O : DiskBoundedBy o)
    (hD : range D.map ⊆ interior (range O.map))
    (hE : range E.map ⊆ interior (range O.map)) (a : ℝ) :
    ∃ (H : ℂ ≃ₜ ℂ) (s : ℤ), (s = 1 ∨ s = -1) ∧
      EqOn H id (interior (range O.map))ᶜ ∧
      ∀ z : ClosedDisk, ‖z.val‖ ≤ 1/2 →
        H (D.map z) = E.map ⟨signMap s a z.val,by
          change dist (signMap s a z.val) 0 ≤ 1
          rw [dist_zero_right,signMap_norm]
          exact disk_norm_le z⟩ := by
  obtain ⟨G,_,hG,hIm,_⟩ := exists_relative_jordan_change D E O hD hE
  let d := diskImageHomeomorph D
  let e := diskImageHomeomorph E
  let V := (G.image (range D.map)).trans (Homeomorph.setCongr hIm)
  let U := d.trans (V.trans e.symm)
  have hEq (z : ClosedDisk) : E.map (U z) = G (D.map z) :=
    congrArg Subtype.val (e.apply_symm_apply (V (d z)))
  have hImage : G '' interior (range D.map) = interior (range E.map) := by
    rw [G.image_interior,hIm]
  have hInt (z : ClosedDisk) : ‖(U z).val‖ < 1 ↔ ‖z.val‖ < 1 := by
    rw [← disk_interior_iff E,← disk_interior_iff D,hEq,← hImage,G.injective.mem_set_image]
  let b : Metric.sphere (0 : ℂ) 1 ≃ₜ {z : ClosedDisk // ‖z.val‖ = 1} :=
    { toFun := fun z => ⟨sphereInDisk z,mem_sphere_zero_iff_norm.mp z.property⟩
      invFun := fun z => ⟨z.val.val,mem_sphere_zero_iff_norm.mpr z.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  have hBund (z : ClosedDisk) : ‖z.val‖ = 1 ↔ ‖(U z).val‖ = 1 := by
    exact ⟨fun hz => le_antisymm (disk_norm_le _) (le_of_not_gt
      (fun h => hz.not_lt ((hInt z).mp h))),
      fun hz => le_antisymm (disk_norm_le _) (le_of_not_gt
      (fun h => hz.not_lt ((hInt z).mpr h)))⟩
  let θ := b.trans ((U.subtype hBund).trans b.symm)
  have hθ (w : Metric.sphere (0 : ℂ) 1) : sphereInDisk (θ w) = U (sphereInDisk w) := by
    exact congrArg Subtype.val (b.apply_symm_apply (U.subtype hBund (b w)))
  obtain ⟨s,M,hs,hM,hMN⟩ := disk_homeomorph_with_prescribed_linear_germ a θ
  let L := d.symm.trans (M.trans e)
  let _ : CompactSpace ClosedDisk := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
  have hClosedD : IsClosed (range D.map) := (isCompact_range D.map.continuous).isClosed
  have hClosedE : IsClosed (range E.map) := (isCompact_range E.map.continuous).isClosed
  have hBoundary (x : range D.map) (hx : x.val ∈ frontier (range D.map)) :
      (L x).val = G x.val := by
    let z := d.symm x
    have hz : ‖z.val‖ = 1 := le_antisymm (disk_norm_le z) (le_of_not_gt (fun hn =>
      hx.2 (by
        have he : D.map z = x.val := congrArg Subtype.val (d.apply_symm_apply x)
        rw [← he,disk_interior_iff]
        exact hn)))
    let w : Metric.sphere (0 : ℂ) 1 := ⟨z.val,mem_sphere_zero_iff_norm.mpr hz⟩
    have hzw : sphereInDisk w = z := rfl
    change E.map (M z) = G x.val
    rw [← hzw,hM,hθ,hEq,hzw]
    exact congrArg G (congrArg Subtype.val (d.apply_symm_apply x))
  obtain ⟨H,hHI,hHO⟩ := replace_on_closed_carrier G hClosedD hClosedE hIm L hBoundary
  refine ⟨H,s,hs,?_,?_⟩
  · intro x hx
    have hx' : x ∉ interior (range D.map) := fun h => hx (hD (interior_subset h))
    exact (hHO hx').trans (hG hx)
  · intro z hz
    have hL := hHI (d z)
    change H (D.map z) = E.map (M (d.symm (d z))) at hL
    rw [d.symm_apply_apply] at hL
    exact hL.trans (congrArg E.map (Subtype.ext (hMN ⟨z,hz⟩)))

end WP.Topology.RelativeDiskGermChange
