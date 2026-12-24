import Papers.WP.Proof.Geometry.ActualEvenPointMaps
import Papers.WP.Proof.Geometry.ActualNativeCyclicFaces.OrbitMonodromy

/-! Loops in an actual closed chamber of a geometric double have
monodromy in the original chamber group, including loops touching seams. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicModel.ConvexDomain

open WP.V5.Stage1.CyclicFaces

variable (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ] [DiscreteTopology Γ]
variable (C : Set ℍ) (hInv : Invariant Γ C) (hClosed : IsClosed C)
variable (hConv : GeodesicallyConvex C) (hGeo : LocallyGeodesicBoundary C)
variable (o : ℍ) (ho : o ∈ interior C)

local notation "E" => wallEvenSL Γ C o ho
local notation "π" => OrbitSurface.projection Γ
local notation "πD" => OrbitSurface.projection E
local notation "ι" => wallLeftMap Γ C o ho

section

include hInv hClosed hConv hGeo

set_option maxHeartbeats 950000 in
-- Lifting the restricted path to the original cover and comparing actual lifted endpoints.
/-- A subgroup carried by the actual closed chamber of a geometric double
is contained in the literal original matrix group, even at the seams. -/
theorem actual_double_closed_chamber_monodromy_le
    (U : Set (OrbitSurface E)) (hU : U ⊆ range ι)
    (z : ℍ) (hzC : z ∈ C) (hz : πD z ∈ U) :
    letI : DiscreteTopology E := wallEvenSL_discrete Γ C hInv hClosed hConv hGeo o ho
    letI : IsCancelSMul E ℍ := wallEvenSL_free Γ C hInv hClosed hConv hGeo o ho
    (subregionDeckGroup E U z hz).map (Subgroup.subtype E) ≤ Γ := by
  let : DiscreteTopology E := wallEvenSL_discrete Γ C hInv hClosed hConv hGeo o ho
  let : IsCancelSMul E ℍ := wallEvenSL_free Γ C hInv hClosed hConv hGeo o ho
  rintro _ ⟨δ,hδ,rfl⟩
  have hJ := (mem_subregionDeckGroup_iff_joinedIn E U z hz δ).mp hδ
  let P := hJ.somePath
  let e := (wallOrbitMap_isometry Γ C o ho hInv hClosed hConv hGeo 1
    (wallGeneratedGroup Γ C o ho).one_mem).isEmbedding.toHomeomorph
  let f : C(unitInterval,range ι) := ⟨fun t => ⟨πD (P t),hU (hJ.somePath_mem t)⟩,
    ((OrbitSurface.continuous_projection E).comp P.continuous).subtype_mk _⟩
  let b : Space Γ C := restrictedProjection Γ C ⟨z,hzC⟩
  have hF₀ : e.symm (f 0) = b := by
    apply e.injective
    apply Subtype.ext
    change (e (e.symm (f 0))).val = ι b
    rw [e.apply_symm_apply,wallLeftMap_restricted]
    exact congrArg πD P.source
  have hF₁ : e.symm (f 1) = b := by
    apply e.injective
    apply Subtype.ext
    change (e (e.symm (f 1))).val = ι b
    rw [e.apply_symm_apply,wallLeftMap_restricted]
    exact (congrArg πD P.target).trans (OrbitSurface.projection_smul E δ z)
  let H : C(unitInterval,OrbitSurface Γ) := ⟨fun t => (e.symm (f t)).val,
    continuous_subtype_val.comp (e.symm.continuous.comp f.continuous)⟩
  have hH₀ : H 0 = π z := congrArg Subtype.val hF₀
  have hH₁ : H 1 = π z := congrArg Subtype.val hF₁
  let cov := OrbitSurface.projection_isCoveringMap Γ
  let Q := cov.liftPath H z hH₀
  have hQ : π ∘ Q = H := cov.liftPath_lifts H z hH₀
  have hQt (t : unitInterval) : π (Q t) = H t := congrFun hQ t
  have hQ₀ : Q 0 = z := cov.liftPath_zero H z hH₀
  have hQin (t : unitInterval) : Q t ∈ C := by
    rw [← preimage_imageDomain Γ C hInv]
    change π (Q t) ∈ imageDomain Γ C
    rw [hQt t]
    exact (e.symm (f t)).property
  have hBoth : πD ∘ (Q : unitInterval → ℍ) = πD ∘ P := by
    funext t
    let w : C := ⟨Q t,hQin t⟩
    have he : restrictedProjection Γ C w = e.symm (f t) :=
      Subtype.ext (congrFun hQ t)
    change πD (Q t) = πD (P t)
    rw [← wallLeftMap_restricted Γ C o ho w,he]
    exact congrArg Subtype.val (e.apply_symm_apply (f t))
  have hQP : (Q : unitInterval → ℍ) = P :=
    (OrbitSurface.projection_isCoveringMap E).eq_of_comp_eq Q.continuous P.continuous
      hBoth 0 (hQ₀.trans P.source.symm)
  have hProj : π z = π (δ • z) := by
    rw [← P.target,← congrFun hQP 1,hQt 1,hH₁]
  obtain ⟨γ,hγ⟩ := (OrbitSurface.projection_eq_iff Γ z (δ • z)).mp hProj
  let γ' : E := ⟨γ,wallEvenSL_contains Γ C o ho γ.property⟩
  have hEq : γ' = δ := IsCancelSMul.right_cancel γ' δ z hγ
  change (δ : SL(2, ℝ)) ∈ Γ
  rw [← hEq]
  exact γ.property

end

end WP.Geometry.HyperbolicModel.ConvexDomain
