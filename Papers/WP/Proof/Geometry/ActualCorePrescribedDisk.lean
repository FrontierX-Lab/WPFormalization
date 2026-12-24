import Papers.WP.Proof.Geometry.ActualCorePairedBoundaryArcs
import Papers.WP.Proof.Geometry.ActualCoreDiskCharacteristic
import Papers.WP.Proof.Topology.ClosedDiskPrescribedBoundaryHomeomorph
import Papers.WP.Proof.Geometry.ActualPairedDiskClassification

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric _root_.Topology
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicCusps WP.Topology.PlanarJordanBridge
open WP.Topology.StandardPolygonDisk WP.Topology.PrescribedSphereExtension

namespace WP.Geometry.HyperbolicDirichlet.CoreMatching

abbrev PiDisk := closedBall (0 : Fin 2 → ℝ) 1

/-- Genuine Jordan closed-fill homeomorphism, with actual inverse and both image tests. -/
theorem exists_jordanFillDiskHomeomorph (C : Set Schoenflies.Plane)
    (hJ : Schoenflies.IsJordanCurve C) :
    ∃ p : PiDisk ≃ₜ ↥(C ∪ Schoenflies.inside C),
      (∀ x : PiDisk, (p x).val ∈ C ↔ x.val ∈ sphere 0 1) ∧
      (∀ x : PiDisk, (p x).val ∈ Schoenflies.inside C ↔ x.val ∈ ball 0 1) := by
  obtain ⟨f, g, hfc, hgc, hfS, hgB, hgf, hfi, hfb⟩ :=
    WP.Topology.ClosedSquareModel.exists_jordan_closed_square_parameterization C hJ
  let p : PiDisk ≃ₜ ↥(C ∪ Schoenflies.inside C) :=
    { toFun := fun x => ⟨f x, hfS x.property⟩
      invFun := fun y => ⟨g y, hgB y.property⟩
      left_inv := fun x => Subtype.ext (hgf.1 x.property)
      right_inv := fun y => Subtype.ext (hgf.2 y.property)
      continuous_toFun :=
        (continuousOn_iff_continuous_domRestrict.mp hfc).subtype_mk _
      continuous_invFun :=
        (continuousOn_iff_continuous_domRestrict.mp hgc).subtype_mk _ }
  have hfinj : InjOn f (closedBall 0 1) := by
    intro x hx y hy he
    calc
      x = g (f x) := (hgf.1 hx).symm
      _ = g (f y) := congrArg g he
      _ = y := hgf.1 hy
  refine ⟨p, ?_, ?_⟩
  · intro x
    change f x.val ∈ C ↔ x.val ∈ sphere 0 1
    constructor
    · intro hx
      obtain ⟨y, hy, he⟩ := hfb.symm ▸ hx
      have heq : y = x.val := hfinj (sphere_subset_closedBall hy) x.property he
      exact heq ▸ hy
    · intro hx
      rw [← hfb]
      exact ⟨x.val, hx, rfl⟩
  · intro x
    change f x.val ∈ Schoenflies.inside C ↔ x.val ∈ ball 0 1
    constructor
    · intro hx
      obtain ⟨y, hy, he⟩ := hfi.symm ▸ hx
      have heq : y = x.val := hfinj (ball_subset_closedBall hy) x.property he
      exact heq ▸ hy
    · intro hx
      rw [← hfi]
      exact ⟨x.val, hx, rfl⟩

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (δ : ℝ) (hδ : 0 < δ)

include hf hδ in
/-- The true closed truncated cell is a disk from its PROVED Jordan closed-fill geometry. -/
theorem exists_truncatedDiskHomeomorph_of_jordan
    (hJ : Schoenflies.IsJordanCurve
      (frontier (actualCorePlaneChart '' actualTruncatedCell Γ o δ)))
    (hfill : actualCorePlaneChart '' actualTruncatedCell Γ o δ =
      frontier (actualCorePlaneChart '' actualTruncatedCell Γ o δ) ∪
        Schoenflies.inside (frontier (actualCorePlaneChart '' actualTruncatedCell Γ o δ))) :
    ∃ p : PiDisk ≃ₜ actualTruncatedCell Γ o δ,
      ∀ x : PiDisk, (p x).val ∈ frontier (actualTruncatedCell Γ o δ) ↔
        x.val ∈ sphere 0 1 := by
  let L := actualTruncatedCell Γ o δ
  let S := actualCorePlaneChart '' L
  let C := frontier S
  obtain ⟨e, heF, _heI⟩ := exists_jordanFillDiskHomeomorph C hJ
  let hS : ↥(C ∪ Schoenflies.inside C) ≃ₜ S := Homeomorph.setCongr hfill.symm
  let j := actualTruncatedPlaneHomeomorph Γ o δ
  let p := e.trans (hS.trans j.symm)
  have hval (x : PiDisk) : actualCorePlaneChart (p x) = (e x).val := by
    exact congrArg Subtype.val (j.apply_symm_apply (hS (e x)))
  refine ⟨p, fun x => ?_⟩
  rw [← heF x]
  constructor
  · intro hx
    have hm : actualCorePlaneChart (p x) ∈ C := by
      dsimp only [C, S, L]
      rw [← actualCorePlaneChart_frontier Γ o δ hf hδ]
      exact ⟨p x, hx, rfl⟩
    rwa [hval] at hm
  · intro hx
    have hm : actualCorePlaneChart (p x) ∈ C := by rwa [hval]
    dsimp only [C, S, L] at hm
    rw [← actualCorePlaneChart_frontier Γ o δ hf hδ] at hm
    obtain ⟨z, hz, he⟩ := hm
    have heq : z = (p x).val := (isOpenEmbedding_actualCorePlaneChart).injective he
    exact heq ▸ hz

/-- The sphere subtype is the actual boundary subset of the closed Pi disk. -/
def piSphereNesting : sphere (0 : Fin 2 → ℝ) 1 ≃ₜ
    {x : PiDisk // x.val ∈ sphere 0 1} where
  toFun x := ⟨⟨x.val, sphere_subset_closedBall x.property⟩, x.property⟩
  invFun x := ⟨x.val.val, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable (p : PiDisk ≃ₜ actualTruncatedCell Γ o δ)
    (hF : ∀ x : PiDisk, (p x).val ∈ frontier (actualTruncatedCell Γ o δ) ↔
      x.val ∈ sphere 0 1)

def baseSphereBoundary : sphere (0 : Fin 2 → ℝ) 1 ≃ₜ
    frontier (actualTruncatedCell Γ o δ) :=
  piSphereNesting.trans ((p.subtype (fun x => (hF x).symm)).trans
    ((IsEmbedding.subtypeVal : IsEmbedding
      (Subtype.val : actualTruncatedCell Γ o δ → ℍ)).homeomorphOfSubsetRange
      (fun z hz => ⟨⟨z, (isClosed_actualTruncatedCell Γ o δ).frontier_subset hz⟩, rfl⟩)))

variable (b : sphere (0 : ℂ) 1 ≃ₜ frontier (actualTruncatedCell Γ o δ))

/-- Correct the actual base disk at its genuine sphere by the prescribed boundary circle. -/
def prescribedDiskCorrection : sphere (0 : Fin 2 → ℝ) 1 ≃ₜ
    sphere (0 : Fin 2 → ℝ) 1 :=
  complexPiSphereHomeomorph.symm.trans (b.trans (baseSphereBoundary Γ o δ p hF).symm)

def prescribedTruncatedDiskHomeomorph : closedBall (0 : ℂ) 1 ≃ₜ actualTruncatedCell Γ o δ :=
  complexPiDiskHomeomorph.trans
    ((closedBallExtension (prescribedDiskCorrection Γ o δ p hF b)).trans p)

theorem prescribedTruncatedDiskHomeomorph_sphere (z : sphere (0 : ℂ) 1) :
    (prescribedTruncatedDiskHomeomorph Γ o δ p hF b
      ⟨z.val, sphere_subset_closedBall z.property⟩).val = (b z).val := by
  let u := complexPiSphereHomeomorph z
  let sphereMap := baseSphereBoundary Γ o δ p hF
  let corr := prescribedDiskCorrection Γ o δ p hF b
  change (p (closedBallExtension corr
    (complexPiDiskHomeomorph ⟨z.val, sphere_subset_closedBall z.property⟩))).val = (b z).val
  have he : complexPiDiskHomeomorph ⟨z.val, sphere_subset_closedBall z.property⟩ =
      ⟨u.val, sphere_subset_closedBall u.property⟩ := rfl
  rw [he]
  have harg : closedBallExtension corr ⟨u.val, sphere_subset_closedBall u.property⟩ =
      ⟨(corr u).val, sphere_subset_closedBall (corr u).property⟩ :=
    Subtype.ext (closedBallExtension_sphere corr u)
  rw [harg]
  change (sphereMap (sphereMap.symm (b (complexPiSphereHomeomorph.symm
    (complexPiSphereHomeomorph z))))).val = (b z).val
  rw [complexPiSphereHomeomorph.symm_apply_apply, sphereMap.apply_symm_apply]


theorem prescribedTruncatedDiskHomeomorph_frontier (x : closedBall (0 : ℂ) 1) :
    (prescribedTruncatedDiskHomeomorph Γ o δ p hF b x).val ∈
      frontier (actualTruncatedCell Γ o δ) ↔ x.val ∈ sphere 0 1 := by
  let H := prescribedTruncatedDiskHomeomorph Γ o δ p hF b
  constructor
  · intro hx
    obtain ⟨z, hz⟩ := b.surjective ⟨(H x).val, hx⟩
    have he : H ⟨z.val, sphere_subset_closedBall z.property⟩ = H x := by
      apply Subtype.ext
      exact (prescribedTruncatedDiskHomeomorph_sphere Γ o δ p hF b z).trans
        (congrArg Subtype.val hz)
    exact (congrArg Subtype.val (H.injective he)) ▸ z.property
  · intro hx
    have he := prescribedTruncatedDiskHomeomorph_sphere Γ o δ p hF b ⟨x.val, hx⟩
    exact he.symm ▸ (b ⟨x.val, hx⟩).property

theorem prescribedTruncatedDiskHomeomorph_interior (x : closedBall (0 : ℂ) 1) :
    (prescribedTruncatedDiskHomeomorph Γ o δ p hF b x).val ∈
      interior (actualTruncatedCell Γ o δ) ↔ x.val ∈ ball 0 1 := by
  rw [← self_sdiff_frontier, mem_sdiff, and_iff_right
    (prescribedTruncatedDiskHomeomorph Γ o δ p hF b x).property,
    prescribedTruncatedDiskHomeomorph_frontier]
  simpa only [← self_sdiff_frontier, mem_sdiff, mem_sphere, mem_ball,
    dist_zero_right, not_le] using (mem_closedBall.mp x.property).lt_iff_ne.symm

variable (F : Finset Γ) (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (P : ActualIdealIndex Γ o F hD → SL(2, ℝ)) (q : ActualIdealIndex Γ o F hD → ℝ)
    (hq : ∀ i, q i ≠ 0)
variable (hpole : ∀ i : ActualIdealIndex Γ o F hD, orderedDirichletVertex Γ o F hD i =
  kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (P i)) Complex.I)
    (hhigh : ∀ i : ActualIdealIndex Γ o F hD,
      actualIdealStripThreshold Γ hf o F hD i (P i) (hpole i) < actualHorocycleHeight (q i) δ)
    (havoid : ∀ i : ActualIdealIndex Γ o F hD,
      Disjoint (actualClosedCuspCap (P i) (actualHorocycleHeight (q i) δ))
        (actualIdealForbidden Γ o F hD i))
    (hdisj : Pairwise (fun i k : ActualIdealIndex Γ o F hD => Disjoint
      (actualClosedCuspCap (P i) (actualHorocycleHeight (q i) δ))
      (actualClosedCuspCap (P k) (actualHorocycleHeight (q k) δ))))
    (hcut : actualTruncatedCell Γ o δ = dirichletCell Γ o \
      ⋃ i : ActualIdealIndex Γ o F hD,
        {z : ℍ | actualHorocycleHeight (q i) δ < ((P i)⁻¹ • z).im})

variable (γ : ActualIdealIndex Γ o F hD → Γ) (hprim : ∀ i, γ i ∈ primitiveParabolics Γ)
    (hform : ∀ i, HyperbolicMargulis.inFrame (P i) (γ i) =
      HyperbolicModel.Axial.AxisClassification.unipotent (q i) ∨
      HyperbolicMargulis.inFrame (P i) (γ i) =
        -HyperbolicModel.Axial.AxisClassification.unipotent (q i))
    (hδe : δ < 1 / 8)


include hf hδ F hD P q hq hpole hhigh havoid hdisj hcut γ hprim hform hδe in
/-- The original SAME-configuration Jordan geometry supplies the base disk internally. -/
theorem exists_configTruncatedDiskHomeomorph :
    ∃ p : PiDisk ≃ₜ actualTruncatedCell Γ o δ,
      ∀ x : PiDisk, (p x).val ∈ frontier (actualTruncatedCell Γ o δ) ↔
        x.val ∈ sphere 0 1 := by
  apply exists_truncatedDiskHomeomorph_of_jordan Γ hf o δ hδ
  · simpa only [actualCorePlaneChart, image_comp] using
      actualTruncatedKleinFrontier_isJordanCurve Γ o F hD P q δ hq hδ hf
        hpole hhigh havoid hdisj hcut γ hprim hform hδe
  · simpa only [actualCorePlaneChart, image_comp] using
      actualTruncatedCell_eq_jordan_closed_fill Γ o F hD P q δ hq hδ hf
        hpole hhigh havoid hdisj hcut γ hprim hform hδe

def configBaseDisk : PiDisk ≃ₜ actualTruncatedCell Γ o δ :=
  Classical.choose (exists_configTruncatedDiskHomeomorph Γ hf o δ hδ F hD P q hq
    hpole hhigh havoid hdisj hcut γ hprim hform hδe)

theorem configBaseDisk_frontier (x : PiDisk) :
    (configBaseDisk Γ hf o δ hδ F hD P q hq hpole hhigh havoid hdisj hcut
      γ hprim hform hδe x).val ∈ frontier (actualTruncatedCell Γ o δ) ↔
        x.val ∈ sphere 0 1 :=
  Classical.choose_spec (exists_configTruncatedDiskHomeomorph Γ hf o δ hδ F hD P q hq
    hpole hhigh havoid hdisj hcut γ hprim hform hδe) x

/-- Actual whole-disk homeomorphism with the prescribed true paired/free arcs. -/
def coreMatchingDiskHomeomorph : closedBall (0 : ℂ) 1 ≃ₜ actualTruncatedCell Γ o δ :=
  prescribedTruncatedDiskHomeomorph Γ o δ
    (configBaseDisk Γ hf o δ hδ F hD P q hq hpole hhigh havoid hdisj hcut
      γ hprim hform hδe)
    (configBaseDisk_frontier Γ hf o δ hδ F hD P q hq hpole hhigh havoid hdisj hcut
      γ hprim hform hδe)
    (pairedCoreSphereBoundary Γ hf o F hD P q δ hq hδ hpole hhigh havoid hdisj hcut
      γ hprim hform hδe)

theorem coreMatchingDiskHomeomorph_arc
    (j : Fin (Fintype.card (ActualBoundaryPiece Γ o F hD))) (t : unitInterval) :
    (coreMatchingDiskHomeomorph Γ hf o δ hδ F hD P q hq hpole hhigh havoid hdisj hcut
      γ hprim hform hδe ((coreFiniteSideMatching Γ hf o F hD).arc j t)).val =
        pairedBoundaryArc Γ hf o F hD P q δ hq hδ hpole hhigh havoid hdisj hcut
          (coreBoundaryEnumeration Γ hf o F hD j) t := by
  rw [← standardDiskArc_eq_matchingArc]
  rw [coreMatchingDiskHomeomorph, standardDiskArc,
    prescribedTruncatedDiskHomeomorph_sphere]
  change (pairedCoreFrontierCircle Γ hf o F hD P q δ hq hδ hpole hhigh havoid hdisj hcut
    γ hprim hform hδe ((AddCircle.homeomorphCircle one_ne_zero).symm
      ((AddCircle.homeomorphCircle one_ne_zero)
        (WP.Topology.FiniteCyclicInterval.segmentMap _ (j, t))))).val = _
  rw [Homeomorph.symm_apply_apply]
  exact pairedCoreFrontierCircle_segment Γ hf o F hD P q δ hq hδ
    hpole hhigh havoid hdisj hcut γ hprim hform hδe j t

theorem coreMatchingDiskHomeomorph_frontier (x : closedBall (0 : ℂ) 1) :
    (coreMatchingDiskHomeomorph Γ hf o δ hδ F hD P q hq hpole hhigh havoid hdisj hcut
      γ hprim hform hδe x).val ∈ frontier (actualTruncatedCell Γ o δ) ↔
        x.val ∈ sphere 0 1 :=
  prescribedTruncatedDiskHomeomorph_frontier Γ o δ _ _ _ x

theorem coreMatchingDiskHomeomorph_interior (x : closedBall (0 : ℂ) 1) :
    (coreMatchingDiskHomeomorph Γ hf o δ hδ F hD P q hq hpole hhigh havoid hdisj hcut
      γ hprim hform hδe x).val ∈ interior (actualTruncatedCell Γ o δ) ↔
        x.val ∈ ball 0 1 :=
  prescribedTruncatedDiskHomeomorph_interior Γ o δ _ _ _ x

end WP.Geometry.HyperbolicDirichlet.CoreMatching
