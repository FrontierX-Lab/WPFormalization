import Papers.WP.Proof.Geometry.ActualCutTrimmedMass.ActualTrimmedCutMass
import Papers.WP.Proof.Local.BorderedSource.FiniteAreaCutModel

/-! A coarse actual cut and its refinement compute the same masked
physical area. This is the area comparison for the same ambient subset. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Classical

namespace WP.V5.Stage1.FermiCollar

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain GlobalFactory

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- An actual closed cap in a coarse cut has the masked area of precisely
its fine chambers. All terms use the same original ambient mask. -/
theorem actual_closed_cut_area_eq_sum_refined_mask
    (C F : Finset (Classes.Primitive Γ)) (hCF : C ⊆ F)
    (z : ℍ) (hz : z ∈ cutOpen Γ C) (K : Set (OrbitSurface Γ))
    (hK : MeasurableSet K) (hAvoid : K ⊆ (cutTrace Γ F)ᶜ)
    {n : ℕ} (e : Components Γ F ≃ Fin n) :
    canonicalArea (pieceGroup Γ C z) (pieceDomain Γ C z)
        ((closedPieceAmbientMap Γ C z) ⁻¹' K) =
      ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i =>
        OrbitSurface.projection Γ (lift Γ F (e.symm i)) ∈ ambientComponentImage Γ C z),
        canonicalArea (pieceGroup Γ F (lift Γ F (e.symm i)))
          (pieceDomain Γ F (lift Γ F (e.symm i)))
          ((closedPieceAmbientMap Γ F (lift Γ F (e.symm i))) ⁻¹' K) := by
  let π := OrbitSurface.projection Γ
  let U := ambientComponentImage Γ C z
  let p (i : Fin n) := lift Γ F (e.symm i)
  let V (i : Fin n) := componentImage Γ F (e.symm i)
  let J := (Finset.univ : Finset (Fin n)).filter (fun i => π (p i) ∈ U)
  have hSmall : (cutTrace Γ F)ᶜ ⊆ (cutTrace Γ C)ᶜ := by
    apply compl_subset_compl.mpr
    rintro _ ⟨c,hc,hm⟩
    exact ⟨c,hCF hc,hm⟩
  have hU : U = connectedComponentIn (cutTrace Γ C)ᶜ (π z) :=
    ambientComponentImage_eq_connectedComponentIn Γ C z hz
  have hV (i : Fin n) : V i = connectedComponentIn (cutTrace Γ F)ᶜ (π (p i)) := by
    change ambientComponentImage Γ F (p i) = _
    exact ambientComponentImage_eq_connectedComponentIn Γ F (p i) (lift_mem Γ F _)
  have hBase (i : Fin n) : π (p i) ∈ (cutTrace Γ F)ᶜ := lift_mem Γ F _
  have hWithin (i : Fin n) (hi : i ∈ J) : V i ⊆ U := by
    have hRoot : π (p i) ∈ U := (Finset.mem_filter.mp hi).2
    rw [hU] at hRoot ⊢
    rw [hV i]
    exact (connectedComponentIn_mono (π (p i)) hSmall).trans (connectedComponentIn_eq hRoot).symm.subset
  have hFound (i : Fin n) (x : OrbitSurface Γ) (hx : x ∈ U) (hxi : x ∈ V i) : i ∈ J := by
    have hX : x ∈ connectedComponentIn (cutTrace Γ C)ᶜ (π (p i)) := by
      rw [hV i] at hxi
      exact connectedComponentIn_mono (π (p i)) hSmall hxi
    have hxU : x ∈ connectedComponentIn (cutTrace Γ C)ᶜ (π z) := by
      rwa [←hU]
    have h₁ := connectedComponentIn_eq hX
    have h₂ := connectedComponentIn_eq hxU
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ i,?_⟩
    rw [hU,h₂,←h₁]
    exact mem_connectedComponentIn (hSmall (hBase i))
  have hUnion : (⋃ i : J, V i.val ∩ K) = U ∩ K := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact ⟨hWithin i.val i.property hi.1,hi.2⟩
    · rintro x ⟨hx,hk⟩
      have hFine : x ∈ complement Γ F := hAvoid hk
      rw [←componentImages_cover Γ F] at hFine
      obtain ⟨v,hv⟩ := mem_iUnion.mp hFine
      let i := e v
      have hi : x ∈ V i := by simpa only [V,i,Equiv.symm_apply_apply] using hv
      exact mem_iUnion.mpr ⟨⟨i,hFound i x hx hi⟩,hi,hk⟩
  have hDisjoint : Pairwise (fun i j : J => Disjoint (V i.val ∩ K) (V j.val ∩ K)) := by
    intro i j hij
    exact (componentImages_disjoint Γ F (e.symm.injective.ne (Subtype.val_injective.ne hij))).mono
      inter_subset_left inter_subset_left
  have hMeas (i : J) : MeasurableSet (V i.val ∩ K) :=
    (componentImage_open Γ F _).measurableSet.inter hK
  have hCoarse := (actual_closed_cut_measurePreserving Γ C z hz).measure_preimage hK.nullMeasurableSet
  rw [Measure.restrict_apply hK,inter_comm] at hCoarse
  have hFine (i : Fin n) :
      canonicalArea (pieceGroup Γ F (p i)) (pieceDomain Γ F (p i))
          ((closedPieceAmbientMap Γ F (p i)) ⁻¹' K) =
        OrbitSurface.area Γ (V i ∩ K) := by
    rw [(actual_closed_cut_measurePreserving Γ F (p i) (lift_mem Γ F _)).measure_preimage
      hK.nullMeasurableSet, Measure.restrict_apply hK]
    exact congrArg (OrbitSurface.area Γ) (inter_comm _ _)
  change _ = ∑ i ∈ J, _
  rw [hCoarse,←hUnion,measure_iUnion hDisjoint hMeas,tsum_fintype]
  calc
    _ = ∑ i ∈ J, OrbitSurface.area Γ (V i ∩ K) := Finset.sum_coe_sort J _
    _ = _ := Finset.sum_congr rfl (fun i _ => (hFine i).symm)

end WP.V5.Stage1.FermiCollar
