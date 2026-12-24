import Papers.WP.Proof.Geometry.NativeCoherentLift.NativeDirichletFrontierPushout
import Papers.WP.Proof.Geometry.NativeCoherentLift.CompactNativeDirichletPolygon
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Topology.CWComplex.Abstract.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The actual compact native PSL quotient is obtained by attaching one
standard Mathlib two-cell to the true projected Dirichlet frontier. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology CategoryTheory CategoryTheory.Limits HomotopicalAlgebra
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.CoherentLift
open WP.V5.Local WP.V5.Local.Representation
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces

variable (Γ : Subgroup PSL2) [DiscreteTopology Γ] (hTF : TorsionFree Γ)
variable [hCompact : CompactSpace (OrbitSurface (nativeSurfaceGroup Γ hTF))]
include hTF hCompact

private abbrev E := EuclideanSpace ℝ (Fin 2)

/-- Genuine standard disk coordinates with the exact native frontier test. -/
theorem exists_nativeDirichletDisk :
    ∃ e : (TopCat.disk.{0} 2 : Type) ≃ₜ nativeClosedDirichlet Γ,
      ∀ x, e x ∈ nativeDirichletFrontier Γ ↔ x.down.val ∈ sphere (0 : E) 1 := by
  obtain ⟨F, f, _, hModel, hC, hCenter⟩ := compact_native_dirichlet_actual_polygon Γ hTF
  let L := Complex.orthonormalBasisOneI.repr
  let A := affineRegion f
  obtain ⟨h, _, hClosure, hFrontier⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall
      (convex_affineRegion f) ⟨klein UpperHalfPlane.I, hCenter⟩ hC.isBounded
  have hClosed : h '' A = closedBall 0 1 := by
    simpa only [hC.isClosed.closure_eq] using hClosure
  have hKlein : IsEmbedding klein := by
    change IsEmbedding ((Subtype.val : ball (0 : ℂ) 1 → ℂ) ∘ kleinHomeomorph)
    exact IsEmbedding.subtypeVal.comp kleinHomeomorph.isEmbedding
  let K := nativeClosedDirichlet Γ
  let j : K ≃ₜ A := (hKlein.homeomorphImage K).trans (Homeomorph.setCongr hModel)
  let p : A ≃ₜ closedBall (0 : ℂ) 1 :=
    (h.isEmbedding.homeomorphImage A).trans (Homeomorph.setCongr hClosed)
  have hL : closedBall (0 : ℂ) 1 = L.toHomeomorph ⁻¹' closedBall (0 : E) 1 := by
    ext x
    simp only [mem_closedBall, dist_zero_right, mem_preimage]
    change ‖x‖ ≤ 1 ↔ ‖L x‖ ≤ 1
    rw [L.norm_map]
  let d : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : E) 1 := L.toHomeomorph.sets hL
  let e : (TopCat.disk.{0} 2 : Type) ≃ₜ K :=
    (Homeomorph.ulift : ↑(TopCat.disk.{0} 2) ≃ₜ closedBall (0 : E) 1).trans
    (d.symm.trans (p.symm.trans j.symm))
  refine ⟨e, fun x => ?_⟩
  have hj : klein (e x).val = (j (e x)).val := rfl
  have hp : h (j (e x)).val = (d.symm x.down).val := by
    have he := congrArg Subtype.val (p.apply_symm_apply (d.symm x.down))
    change h (p.symm (d.symm x.down)).val = (d.symm x.down).val at he
    have hh := congrArg Subtype.val (j.apply_symm_apply (p.symm (d.symm x.down)))
    change (j (e x)).val = (p.symm (d.symm x.down)).val at hh
    rw [hh, he]
  have hd : L (d.symm x.down).val = x.down.val := congrArg Subtype.val (d.apply_symm_apply x.down)
  change klein (e x).val ∈ frontier (klein '' K) ↔ _
  have hMembership : (j (e x)).val ∈ frontier A ↔ h (j (e x)).val ∈ sphere (0 : ℂ) 1 := by
    have hs : h '' frontier A = sphere (0 : ℂ) 1 := hFrontier
    rw [← hs]
    exact h.injective.mem_set_image.symm
  rw [hModel, hj, hMembership, hp]
  change dist (d.symm x.down).val 0 = 1 ↔ dist x.down.val 0 = 1
  rw [dist_zero_right, dist_zero_right, ← hd, L.norm_map]

private def nativeDirichletDisk :
    (TopCat.disk.{0} 2 : Type) ≃ₜ nativeClosedDirichlet Γ :=
  (exists_nativeDirichletDisk Γ hTF).choose

private theorem nativeDirichletDisk_frontier (x : (TopCat.disk.{0} 2 : Type)) :
    nativeDirichletDisk Γ hTF x ∈ nativeDirichletFrontier Γ ↔ x.down.val ∈ sphere (0 : E) 1 :=
  (exists_nativeDirichletDisk Γ hTF).choose_spec x

/-- The corresponding boundary equivalence is induced by the same disk map. -/
def nativeDirichletDiskBoundary :
    (TopCat.diskBoundary.{0} 2 : Type) ≃ₜ nativeDirichletFrontier Γ := by
  let d := nativeDirichletDisk Γ hTF
  let ι := TopCat.diskBoundaryInclusion.{0} 2
  let b (x : (TopCat.diskBoundary.{0} 2 : Type)) : nativeDirichletFrontier Γ :=
    ⟨d (ι x), (nativeDirichletDisk_frontier Γ hTF (ι x)).mpr x.down.property⟩
  have hCont : Continuous b := (d.continuous.comp ι.hom.continuous).subtype_mk _
  have hInj : Function.Injective b := by
    intro x y h
    have he : ι x = ι y := d.injective (congrArg Subtype.val h)
    exact ULift.ext _ _ (Subtype.ext (congrArg (fun z : (TopCat.disk.{0} 2 : Type) => z.down.val) he))
  have hSurj : Function.Surjective b := by
    intro y
    let x := d.symm y.val
    have hp : x.down.val ∈ sphere (0 : E) 1 := by
      apply (nativeDirichletDisk_frontier Γ hTF x).mp
      simpa only [x, d, Homeomorph.apply_symm_apply] using y.property
    let z : (TopCat.diskBoundary.{0} 2 : Type) := ⟨⟨x.down.val, hp⟩⟩
    have hz : ι z = x := ULift.ext _ _ (Subtype.ext rfl)
    refine ⟨z, Subtype.ext ?_⟩
    change d (ι z) = y.val
    rw [hz, d.apply_symm_apply]
  letI : CompactSpace (TopCat.diskBoundary.{0} 2 : Type) :=
    inferInstanceAs (CompactSpace (ULift (sphere (0 : E) 1)))
  exact (isHomeomorph_iff_continuous_bijective.mpr ⟨hCont, hInj, hSurj⟩).homeomorph b

/-- The original inclusion of the true projected frontier attaches one
standard two-cell with the actual native disk as characteristic map. -/
def nativeDirichletAttachCells :
    AttachCells.{0} (TopCat.RelativeCWComplex.basicCell.{0} 2)
      (nativeDirichletSkeletonInclusion Γ hTF) := by
  let d : TopCat.disk.{0} 2 ≅ TopCat.of (nativeClosedDirichlet Γ) :=
    TopCat.isoOfHomeo (nativeDirichletDisk Γ hTF)
  let b : TopCat.diskBoundary.{0} 2 ≅ TopCat.of (nativeDirichletFrontier Γ) :=
    TopCat.isoOfHomeo (nativeDirichletDiskBoundary Γ hTF)
  let D := TopCat.disk.{0} 2
  let B := TopCat.diskBoundary.{0} 2
  let f := TopCat.diskBoundaryInclusion.{0} 2
  let hPushout := nativeDirichlet_frontier_pushout Γ hTF
  refine { ι := Unit
           π := id
           cofan₁ := Cofan.mk B (fun _ : Unit => 𝟙 B)
           cofan₂ := Cofan.mk D (fun _ : Unit => 𝟙 D)
           isColimit₁ := Cofan.isColimitMkOfUnique (Iso.refl B) Unit
           isColimit₂ := Cofan.isColimitMkOfUnique (Iso.refl D) Unit
           m := f
           hm := fun _ => by
             change (𝟙 (TopCat.diskBoundary.{0} 2)) ≫ TopCat.diskBoundaryInclusion.{0} 2 =
               TopCat.diskBoundaryInclusion.{0} 2 ≫ 𝟙 (TopCat.disk.{0} 2)
             simp only [Category.id_comp, Category.comp_id]
           g₁ := b.hom ≫ nativeDirichletFrontierProjection Γ hTF
           g₂ := d.hom ≫ TopCat.ofHom (nativeDirichletCellProjection Γ hTF)
           isPushout := ?_ }
  refine hPushout.of_iso' b (Iso.refl _) d (Iso.refl _) ?_ ?_ ?_ ?_
  · simp
  · rfl
  · simp
  · simp

end WP.V5.Stage1.CoherentLift
