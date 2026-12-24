import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MarkedChamberCore
import Papers.WP.Proof.Geometry.ActualNativeCyclicMetric.ProperEndTopology
import Papers.WP.Proof.Geometry.HyperbolicCyclicQuotient
import Papers.WP.Proof.Geometry.FrameOrientation
import Mathlib.Topology.Instances.AddCircle.Real

/-! Transport the original marked chamber's outside half-plane through
the equivariant marking, retaining its exact physical cyclic quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.CoreCover WP.V5.Stage1.CyclicMetric
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates

private def physicalCyclicMarking (A B : SL(2,ℝ)) (W : ℍ ≃ₜ ℍ)
    (hW : ∀ (m : ℤ) (z : ℍ), W (A ^ m • z) = B ^ m • W z) :
    OrbitSurface (Subgroup.zpowers A) ≃ₜ OrbitSurface (Subgroup.zpowers B) := by
  let f : OrbitSurface (Subgroup.zpowers A) → OrbitSurface (Subgroup.zpowers B) :=
    Quotient.lift (OrbitSurface.projection (Subgroup.zpowers B) ∘ W) (fun z t h => by
      obtain ⟨a,ha⟩ := (OrbitSurface.projection_eq_iff _ z t).mp (Quotient.sound h)
      obtain ⟨m,hm⟩ := Subgroup.mem_zpowers_iff.mp a.property
      apply (OrbitSurface.projection_eq_iff _ (W z) (W t)).mpr
      refine ⟨⟨B ^ m,Subgroup.zpow_mem_zpowers B m⟩,?_⟩
      change B ^ m • W z = W t
      rw [← hW]
      apply congrArg W
      change (a : SL(2,ℝ)) • z = t at ha
      simpa only [← hm] using ha)
  have hQ : IsQuotientMap f :=
    (OrbitSurface.isOpenQuotientMap_projection _).isQuotientMap.of_comp_isQuotientMap
      (g := f) ((OrbitSurface.isOpenQuotientMap_projection _).isQuotientMap.comp W.isQuotientMap)
  have hInject : Injective f := by
    intro x y he
    obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective _ x
    obtain ⟨t,rfl⟩ := OrbitSurface.projection_surjective _ y
    have h : OrbitSurface.projection (Subgroup.zpowers B) (W z) =
        OrbitSurface.projection (Subgroup.zpowers B) (W t) := he
    obtain ⟨b,hb⟩ := (OrbitSurface.projection_eq_iff _ (W z) (W t)).mp h
    obtain ⟨m,hm⟩ := Subgroup.mem_zpowers_iff.mp b.property
    apply (OrbitSurface.projection_eq_iff _ z t).mpr
    refine ⟨⟨A ^ m,Subgroup.zpow_mem_zpowers A m⟩,W.injective ?_⟩
    change W (A ^ m • z) = W t
    rw [hW]
    change (b : SL(2,ℝ)) • W z = W t at hb
    simpa only [← hm] using hb
  exact (isHomeomorph_iff_isQuotientMap_injective.mpr ⟨hQ,hInject⟩).homeomorph f

private theorem physicalCyclicMarking_proj (A B : SL(2,ℝ)) (W : ℍ ≃ₜ ℍ)
    (hW : ∀ (m : ℤ) (z : ℍ), W (A ^ m • z) = B ^ m • W z) (z : ℍ) :
    physicalCyclicMarking A B W hW (OrbitSurface.projection (Subgroup.zpowers A) z) =
      OrbitSurface.projection (Subgroup.zpowers B) (W z) := rfl

private theorem halfCylinder_properties {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    [Nonempty Y] (J : Set ℝ) (hJ : J = Ici 0 ∨ J = Iic 0) :
    IsClosed (J ×ˢ (univ : Set Y)) ∧ IsCompact (frontier (J ×ˢ (univ : Set Y))) ∧
      ¬ IsCompact (J ×ˢ (univ : Set Y)) := by
  have hClose : IsClosed J := by
    rcases hJ with rfl | rfl
    · exact isClosed_Ici
    · exact isClosed_Iic
  have hFront : frontier J = {0} := by
    rcases hJ with rfl | rfl
    · exact frontier_Ici
    · exact frontier_Iic
  refine ⟨hClose.prod isClosed_univ,?_,?_⟩
  · have hEq (D : Set ℝ) : D ×ˢ (univ : Set Y) = Prod.fst ⁻¹' D := by
      ext z
      exact ⟨fun h => h.1,fun h => ⟨h,mem_univ _⟩⟩
    rw [hEq J,← isOpenMap_fst.preimage_frontier_eq_frontier_preimage continuous_fst,hFront,← hEq]
    exact isCompact_singleton.prod isCompact_univ
  · intro h
    have hProj : Prod.fst '' (J ×ˢ (univ : Set Y)) = J := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact hy.1
      · intro hx
        obtain ⟨y⟩ := ‹Nonempty Y›
        exact ⟨(x,y),⟨hx,mem_univ _⟩,rfl⟩
    have hCompact : IsCompact J := hProj ▸ h.image continuous_fst
    rcases hJ with rfl | rfl
    · obtain ⟨x,hx⟩ := hCompact.bddAbove
      have hd := hx (show max x 0 + 1 ∈ Ici (0 : ℝ) from by
        exact le_trans (le_max_right x 0) (by linarith))
      exact (not_le_of_gt (show x < max x 0 + 1 from (le_max_left _ _).trans_lt (by linarith))) hd
    · obtain ⟨x,hx⟩ := hCompact.bddBelow
      have hd := hx (show min x 0 - 1 ∈ Iic (0 : ℝ) from by
        exact le_trans (by linarith) (min_le_right x 0))
      exact (not_le_of_gt (show min x 0 - 1 < x from (by linarith : min x 0 - 1 < min x 0).trans_le
        (min_le_left _ _))) hd

private theorem quarterTurn_inv_slope (z : ℍ) :
    (quarterTurn⁻¹ • z).re / (quarterTurn⁻¹ • z).im = -(z.re / z.im) := by
  change (↑(quarterTurn⁻¹ • z) : ℂ).re / (↑(quarterTurn⁻¹ • z) : ℂ).im = _
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [quarterTurn_inv_val]
  have hDen : z.re ^ 2 + z.im ^ 2 ≠ 0 := by positivity
  norm_num [Complex.div_re,Complex.div_im,Complex.normSq_apply]
  field_simp [z.im_ne_zero,hDen]

/-- The actual outside half-plane of the original chamber remains a genuine
end after the geometric marking. The axial period of its image is on the
frontier of exactly the literal subgroup convex core. -/
theorem actual_chamber_axis_frontier_of_transported_outside_halfplane
    (K : Subgroup PSL2) (l : SL2Lift K) (g : K)
    (A : SL(2,ℝ)) (hA : 2 < |Matrix.trace A.val|) (W : ℍ ≃ₜ ℍ) (o : ℍ)
    (hB : 2 < |Matrix.trace ((l.equivalence.symm g : l.group) : SL(2,ℝ)).val|)
    (hW : ∀ (m : ℤ) (z : ℍ), W (A ^ m • z) =
      (((l.equivalence.symm g : l.group) : SL(2,ℝ)) ^ m) • W z)
    (J : Set ℝ) (hJ : J = Ici 0 ∨ J = Iic 0)
    (hAvoid : ∀ k : K, k • o ∉ W '' {z : ℍ | (coordinates A hA z).1 ∈ J}) :
    axisSet (g : PSL2) ⊆ frontier (coreDomain K) := by
  let b := l.equivalence.symm g
  let B : SL(2,ℝ) := b
  let P := conjugator B hB
  let U : Set ℍ := {z | (coordinates A hA z).1 ∈ J}
  let X := J ×ˢ (univ : Set (AddCircle (translationLength A)))
  let e := (quotientHomeomorph A hA).symm.trans
    ((physicalCyclicMarking A B W hW).trans (quotientHomeomorph B hB))
  let V := e '' X
  let : Fact (0 < translationLength A) := ⟨translationLength_pos A hA⟩
  let : Fact (0 < translationLength B) := ⟨translationLength_pos B hB⟩
  have hMap (z : ℍ) : e (cylinderMap A hA z) = cylinderMap B hB (W z) := by
    change quotientHomeomorph B hB (physicalCyclicMarking A B W hW
      ((quotientHomeomorph A hA).symm (quotientHomeomorph A hA (OrbitSurface.projection _ z)))) = _
    rw [Homeomorph.symm_apply_apply,physicalCyclicMarking_proj]
    rfl
  obtain ⟨hClosed,hCompact,hNoncompact⟩ := halfCylinder_properties (Y := AddCircle (translationLength A)) J hJ
  have hVClosed : IsClosed V := e.isClosedMap _ hClosed
  have hVFront : IsCompact (frontier V) := e.image_frontier X ▸ hCompact.image e.continuous
  have hVNoncompact : ¬ IsCompact V := fun h => hNoncompact (e.isEmbedding.isCompact_iff.mpr h)
  obtain ⟨R,hR,hTail | hTail⟩ := compact_frontier_contains_cylinder_tail hVClosed hVFront hVNoncompact
  all_goals
    have hUnpack {z : ℍ} (hz : cylinderMap B hB z ∈ V) : z ∈ W '' U := by
      let w := W.symm z
      obtain ⟨v,hv,he⟩ := hz
      have h : v = cylinderMap A hA w := e.injective (by
        rw [hMap,W.apply_symm_apply]
        exact he)
      rw [h] at hv
      exact ⟨w,hv.1,W.apply_symm_apply z⟩
    have hgPSL : (QuotientGroup.mk B : PSL2) = (g : PSL2) :=
      (l.projects b).trans (congrArg Subtype.val (l.equivalence.apply_symm_apply g))
    have ha : IsAxial (g : PSL2) := hgPSL ▸ (isAxial_mk_iff B).mpr hB
    have hAxis : axisSet (g : PSL2) = range (conjugateAxis P) := by
      apply axisSet_eq_range _ _ (isometry_conjugateAxis P) _ (translationLength_pos _ hB)
      intro t
      rw [← hgPSL]
      exact hyperbolicAxis_translates B hB t
  · refine actual_chamber_axis_frontier_of_signed_orbit_bound K l o P R hR.le ?_ g ha hAxis
    intro k
    apply (div_le_iff₀ (P⁻¹ • (k • o)).im_pos).mp
    apply le_of_not_gt
    intro hk
    exact hAvoid k (hUnpack (hTail ⟨hk,mem_univ _⟩))
  · let Q := P * quarterTurn
    have hAxisQ : axisSet (g : PSL2) = range (conjugateAxis Q) :=
      hAxis.trans (WP.Geometry.HyperbolicCollar.range_conjugateAxis_quarterTurn P).symm
    refine actual_chamber_axis_frontier_of_signed_orbit_bound K l o Q R hR.le ?_ g ha hAxisQ
    intro k
    apply (div_le_iff₀ (Q⁻¹ • (k • o)).im_pos).mp
    have hh : -R ≤ (P⁻¹ • (k • o)).re / (P⁻¹ • (k • o)).im := by
      apply le_of_not_gt
      intro hk
      exact hAvoid k (hUnpack (hTail ⟨hk,mem_univ _⟩))
    change ((P * quarterTurn)⁻¹ • (k • o)).re / ((P * quarterTurn)⁻¹ • (k • o)).im ≤ R
    rw [mul_inv_rev,mul_smul,quarterTurn_inv_slope]
    linarith only [hh]

#print axioms actual_chamber_axis_frontier_of_transported_outside_halfplane

end WP.V5.BoundaryRelabelProposal
