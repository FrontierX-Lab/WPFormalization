import Papers.WP.Proof.Topology.JordanDiskComponentImage
import Papers.WP.Proof.Topology.PlanarSquareNormalization
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible

/-!
# A Jordan boundary and local charts give global univalence

The inverse below is a lift of the identity through the covering obtained
from the actual compactified map. It is not an independently chosen filling.
-/

noncomputable section
open Set Metric Topology Schoenflies

namespace WP.Topology.JordanDisk

/-- The nested interior subtype is exactly the usual complex open unit disk. -/
def interiorBallHomeomorph : diskInterior ≃ₜ ball (0 : ℂ) 1 where
  toFun z := ⟨z.val.val, by
    simpa only [mem_ball, dist_zero_right, diskInterior, mem_ofPred_eq] using z.property⟩
  invFun z := ⟨⟨z.val, by
    simpa only [mem_closedBall, dist_zero_right] using
      (show ‖(z : ℂ)‖ < 1 by simpa only [mem_ball, dist_zero_right] using z.property).le⟩,
    by simpa only [mem_ball, dist_zero_right, diskInterior, mem_ofPred_eq] using z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Simple connectedness comes from the proved ambient Schoenflies theorem. -/
theorem simplyConnected_inside {C : Set Plane} (hC : IsJordanCurve C) :
    SimplyConnectedSpace (inside C) := by
  obtain ⟨e⟩ := hC.homeomorph_modelCurve
  obtain ⟨H, hH⟩ := jordan_schoenflies_of_homeomorph hC isJordanCurve_modelCurve e
  have hHC : H '' C = modelCurve := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hH ⟨x, hx⟩]
      exact (e ⟨x, hx⟩).property
    · intro hy
      obtain ⟨x, hx⟩ := e.surjective ⟨y, hy⟩
      refine ⟨x.val, x.property, ?_⟩
      rw [hH x]
      exact congrArg Subtype.val hx
  have hinside : H '' inside C = Plane.openSquare 0 1 := by
    rw [PlanarSquareNormalization.image_inside, hHC, inside_modelCurve]
  have : ContractibleSpace (Plane.openSquare 0 1) :=
    (Plane.convex_openSquare 0 1).contractibleSpace
      ⟨0, by simp [Plane.openSquare, Plane.supDist, Plane.supNorm]⟩
  exact ((H.image (inside C)).trans
    (Homeomorph.setCongr hinside)).toHomotopyEquiv.simplyConnectedSpace

/-- Both inverse identities are proved for the actual covering restriction. -/
theorem exists_interior_homeomorph {C : Set Plane} (F : C(ClosedDisk, Plane))
    (hlocal : IsLocalHomeomorphOn F diskInterior)
    (hboundary : ∀ z : sphere (0 : ℂ) 1, F (boundaryInclusion z) ∈ C)
    (hC : IsJordanCurve C) :
    ∃ e : diskInterior ≃ₜ inside C, ∀ z, (e z : Plane) = F z.val := by
  have hpre : F ⁻¹' inside C = diskInterior := by
    apply Subset.antisymm
    · exact preimage_subset_diskInterior F hboundary inside_subset_compl
    · intro z hz
      exact interior_mem_inside F hlocal hboundary hC hz
  let A := F ⁻¹' inside C
  let p : A → inside C := (inside C).restrictPreimage F
  have hp : IsCoveringMap p :=
    (component_covering F hlocal hboundary inside_subset_compl).isCoveringMap_restrictPreimage
  have : ContractibleSpace (ball (0 : ℂ) 1) :=
    (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  have : ContractibleSpace diskInterior := interiorBallHomeomorph.contractibleSpace
  let eA : A ≃ₜ diskInterior := Homeomorph.setCongr hpre
  have : ContractibleSpace A := eA.contractibleSpace
  have : SimplyConnectedSpace (inside C) := simplyConnected_inside hC
  have : LocallyPathConnectedSpace (inside C) :=
    (jordan_curve_theorem hC).isOpen_inside.locallyPathConnectedSpace
  let a₀ : A := ⟨⟨0, by simp⟩,
    interior_mem_inside F hlocal hboundary hC (by simp [diskInterior])⟩
  obtain ⟨s, hs, _⟩ := hp.existsUnique_continuousMap_lifts
    (ContinuousMap.id (inside C)) (p a₀) a₀ rfl
  have hright : p ∘ s = id := hs.2
  have hleft : s ∘ p = id := by
    apply hp.eq_of_comp_eq (s.continuous.comp hp.continuous) continuous_id
      (funext fun z => congrFun hright (p z)) a₀ hs.1
  let e : A ≃ₜ inside C :=
    { toFun := p
      invFun := s
      left_inv := fun z => congrFun hleft z
      right_inv := fun z => congrFun hright z
      continuous_toFun := hp.continuous
      continuous_invFun := s.continuous }
  exact ⟨eA.symm.trans e, fun _ => rfl⟩

/-- The actual bounded Jordan domain in the original complex coordinates. -/
def boundedJordanDomain (C : Set ℂ) : Set ℂ :=
  PlanarJordanBridge.complexPlaneHomeomorph ⁻¹'
    inside (PlanarJordanBridge.complexPlaneHomeomorph '' C)

/-- A generic continuous disk map with a genuine boundary homeomorphism is
globally univalent in its interior whenever it is locally a homeomorphism there. -/
theorem exists_complex_interior_homeomorph {C : Set ℂ} (F : C(ClosedDisk, ℂ))
    (hlocal : IsLocalHomeomorphOn F diskInterior)
    (boundary : sphere (0 : ℂ) 1 ≃ₜ C)
    (hboundary : ∀ z, F (boundaryInclusion z) = (boundary z : ℂ)) :
    ∃ e : ball (0 : ℂ) 1 ≃ₜ boundedJordanDomain C,
      ∀ z, (e z : ℂ) = F (interiorBallHomeomorph.symm z).val := by
  let E := PlanarJordanBridge.complexPlaneHomeomorph
  let G : C(ClosedDisk, Plane) := ⟨E ∘ F, E.continuous.comp F.continuous⟩
  let g : C(sphere (0 : ℂ) 1, Plane) :=
    ⟨fun z => E (boundary z), E.continuous.comp (continuous_subtype_val.comp boundary.continuous)⟩
  have hgrange : range g = E '' C := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨boundary z, (boundary z).property, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨w, hw⟩ := boundary.surjective ⟨z, hz⟩
      exact ⟨w, congrArg (fun t : C => E t) hw⟩
  have hg : IsJordanCurve (E '' C) := by
    rw [← hgrange]
    exact PlanarJordanBridge.isJordanCurve_range g
      (E.injective.comp (Subtype.val_injective.comp boundary.injective))
  have hGloc : IsLocalHomeomorphOn G diskInterior :=
    E.isLocalHomeomorph.isLocalHomeomorphOn.comp hlocal (fun _ _ => mem_univ _)
  have hGbdy (z : sphere (0 : ℂ) 1) : G (boundaryInclusion z) ∈ E '' C := by
    exact ⟨boundary z, (boundary z).property, congrArg E (hboundary z).symm⟩
  obtain ⟨e, he⟩ := exists_interior_homeomorph G hGloc hGbdy hg
  let eD : boundedJordanDomain C ≃ₜ inside (E '' C) := E.subtype fun _ => Iff.rfl
  refine ⟨(interiorBallHomeomorph.symm.trans e).trans eD.symm, ?_⟩
  intro z
  apply E.injective
  change E (E.symm (e (interiorBallHomeomorph.symm z) : Plane)) =
    G (interiorBallHomeomorph.symm z).val
  rw [E.apply_symm_apply]
  exact he (interiorBallHomeomorph.symm z)

/-- Injectivity concerns precisely the given F, not another Jordan filling. -/
theorem complex_interior_injective {C : Set ℂ} (F : C(ClosedDisk, ℂ))
    (hlocal : IsLocalHomeomorphOn F diskInterior)
    (boundary : sphere (0 : ℂ) 1 ≃ₜ C)
    (hboundary : ∀ z, F (boundaryInclusion z) = (boundary z : ℂ)) :
    Function.Injective (fun z : ball (0 : ℂ) 1 =>
      F (interiorBallHomeomorph.symm z).val) := by
  obtain ⟨e, he⟩ := exists_complex_interior_homeomorph F hlocal boundary hboundary
  intro x y hxy
  apply e.injective
  apply Subtype.ext
  rw [he x, he y]
  exact hxy

end WP.Topology.JordanDisk
