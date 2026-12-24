import Papers.WP.Proof.Topology.RetainedPantsChart.RetainedDiskChart
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.PuncturedDiskBoundaryCoordinates

/-! The retained pants chart on the full stock model extends across its two
deleted ends, with the two deleted circles as distinct marked fibers. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set Function Metric _root_.Topology

namespace WP.V5.BoundaryRelabelProposal

open WP.Topology.StandardOrientable WP.Topology.CanonicalOrientableBoundary
open WP.Topology.RetainedPantsChart WP.V5.Spectral.NativePantsBoundaryProof
open LeanEval.Topology.ClassificationOfSurfaces WP.External.PantsCluster

private def labelPoint {j k : Fin 3} (h : k ≠ j) : retainedSphereRegion j :=
  ⟨originalCapCenter k,interior_subset (originalCapCenter_mem_region_interior h)⟩

private theorem capToRegion_cont (j : Fin 3) : Continuous (capToRegion j) :=
  (originalCapping_continuous.comp (continuous_stretchStockCollar j)).subtype_mk _

private theorem cappedStretch_eq_center_of_mem {j k : Fin 3} (hk : k ≠ j)
    {x : StockPants} (hx : x ∈ freeCircleSet 0 3 k) :
    cappedStretch j x = originalCapCenter k := by
  have hStretch : stretchStockCollar j x = x := by
    apply stretchStockCollar_eq_self
    rintro ⟨s,d,_,rfl⟩
    have hd := (collarCylinder_mem_freeSideSet_iff j s d).mp (mem_iUnion.mpr ⟨k,hx⟩)
    subst d
    have h0 : collarCylinder j (s,0) ∈ freeCircleSet 0 3 j :=
      (collarCylinder_at_zero j) ▸ mem_range_self s
    exact (Set.disjoint_left.mp (freeCircleSet_disjoint hk)) hx h0
  simpa only [cappedStretch,hStretch] using
    (planarCapping_eq_center_iff 3 (by decide) _ _).mpr hx

private theorem capToRegion_label {j k : Fin 3} (hk : k ≠ j) (x : StockPants) :
    capToRegion j x = labelPoint hk ↔ x ∈ freeCircleSet 0 3 k := by
  have hVal : capToRegion j x = labelPoint hk ↔ cappedStretch j x = originalCapCenter k :=
    ⟨congrArg Subtype.val,fun h => by
      apply Subtype.ext
      exact h⟩
  rw [hVal]
  refine ⟨fun hx => ?_,cappedStretch_eq_center_of_mem hk⟩
  have hm := (cappedStretch_mem_removed_iff j x).mpr (by
    rcases (ne_iff_otherBoundary j k).mp hk with rfl | rfl
    · exact Or.inl hx
    · exact Or.inr hx)
  rcases hm with hm | hm
  · have he : k = nextBoundary j := originalCapCenter_injective
      (hx.symm.trans (cappedStretch_eq_center_of_mem (nextBoundary_ne j) hm))
    simpa only [he] using hm
  · have he : k = lastBoundary j := originalCapCenter_injective
      (hx.symm.trans (cappedStretch_eq_center_of_mem (lastBoundary_ne j) hm))
    simpa only [he] using hm

/-- Both punctures extend to prescribed labelled collapsed ends on the entire
original stock pair of pants. -/
theorem stock_retained_pants_end_coordinates (j : Fin 3) :
    ∃ (J : ((removedFreeCircles j)ᶜ : Set StockPants) ≃ₜ TwicePuncturedDisk)
      (f : C(StockPants, ℂ)),
      (∀ x, (J x).val = f x.val) ∧
      (∀ x : ((removedFreeCircles j)ᶜ : Set StockPants),
        x.val ∈ freeSideSet 0 3 ↔ ‖(J x).val‖ = 1) ∧
      (∀ x, f x = (1/2 : ℂ) ↔ x ∈ freeCircleSet 0 3 (nextBoundary j)) ∧
      (∀ x, f x = -(1/2 : ℂ) ↔ x ∈ freeCircleSet 0 3 (lastBoundary j)) := by
  obtain ⟨D,hD⟩ := exists_sphere_region_disk_chart j
  let p : Fin 2 → retainedSphereRegion j :=
    ![labelPoint (nextBoundary_ne j),labelPoint (lastBoundary_ne j)]
  let a : Fin 2 → ℂ := fun i => (D (p i)).val
  let b : Fin 2 → ℂ := ![1/2,-(1/2)]
  have hP : Injective p := by
    intro i k h
    fin_cases i <;> fin_cases k
    · rfl
    · exact (otherBoundaries_ne j
        (originalCapCenter_injective (congrArg Subtype.val h))).elim
    · exact (otherBoundaries_ne j
        (originalCapCenter_injective (congrArg Subtype.val h.symm))).elim
    · rfl
  have ha : Injective a := fun i k h => hP (D.injective (Subtype.ext h))
  have hbNe : (1/2 : ℂ) ≠ -(1/2) := by
    intro he
    have hn := congrArg Complex.re he
    norm_num at hn
  have hb : Injective b := by
    intro i k h
    fin_cases i <;> fin_cases k
    · rfl
    · exact (hbNe h).elim
    · exact (hbNe h.symm).elim
    · rfl
  have haB (i : Fin 2) : ‖a i‖ < 1 := by
    have hI : (p i).val ∈ interior (retainedSphereRegion j) := by
      fin_cases i
      · exact originalCapCenter_mem_region_interior (nextBoundary_ne j)
      · exact originalCapCenter_mem_region_interior (lastBoundary_ne j)
    apply lt_of_le_of_ne (mem_closedBall_zero_iff.mp (D (p i)).property)
    intro h
    have hF := (hD (p i)).mpr h
    rw [← frontier_retainedSphereRegion,frontier] at hF
    exact hF.2 hI
  have hNorm : ‖(1/2 : ℂ)‖ < 1 := by
    rw [show (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) by norm_num,Complex.norm_real]
    norm_num
  have hbB (i : Fin 2) : ‖b i‖ < 1 := by
    fin_cases i
    · exact hNorm
    · change ‖-(1/2 : ℂ)‖ < 1
      rw [norm_neg]
      exact hNorm
  obtain ⟨A,hA,hCircle,hMark⟩ := twice_punctured_disk_boundary_parameter_extension
    (Homeomorph.refl _) a b ha hb haB hbB
  have hA_boundary (z : ℂ) : ‖A z‖ = 1 ↔ ‖z‖ = 1 := by
    constructor
    · intro h
      let w : sphere (0 : ℂ) 1 := ⟨A z,mem_sphere_zero_iff_norm.mpr h⟩
      have hw : A w.val = w.val := hCircle w
      have he : z = w.val := A.injective hw.symm
      exact he ▸ h
    · intro h
      let w : sphere (0 : ℂ) 1 := ⟨z,mem_sphere_zero_iff_norm.mpr h⟩
      change ‖A w.val‖ = 1
      rw [hCircle w]
      exact h
  let J₀ : ClosedPantsDisk ≃ₜ ClosedPantsDisk :=
    A.subtype (fun z => by simpa only [mem_closedBall_zero_iff] using (hA z).symm)
  let E := D.trans J₀
  have hE (q : retainedSphereRegion j) (i : Fin 2) : (E q).val = b i ↔ q = p i := by
    rw [← hMark i]
    change A (D q).val = A (D (p i)).val ↔ q = p i
    rw [A.injective.eq_iff,Subtype.val_injective.eq_iff,D.injective.eq_iff]
  have hPunct (q : retainedSphereRegion j) :
      q ∈ puncturedRegionSet j ↔ (E q).val ≠ (1/2 : ℂ) ∧ (E q).val ≠ -(1/2 : ℂ) := by
    change q.val ≠ (p 0).val ∧ q.val ≠ (p 1).val ↔ _
    have hVal (i : Fin 2) : q.val = (p i).val ↔ q = p i :=
      ⟨Subtype.ext,congrArg Subtype.val⟩
    exact and_congr (not_congr ((hVal 0).trans (hE q 0).symm))
      (not_congr ((hVal 1).trans (hE q 1).symm))
  let V : Set ClosedPantsDisk := {x | x.val ≠ (1/2 : ℂ) ∧ x.val ≠ -(1/2 : ℂ)}
  let F : V ≃ₜ TwicePuncturedDisk :=
    { toFun := fun x => ⟨x.val.val,mem_closedBall_zero_iff.mp x.val.property,x.property⟩
      invFun := fun x => ⟨⟨x.val,mem_closedBall_zero_iff.mpr x.property.1⟩,x.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  let G : puncturedRegionSet j ≃ₜ TwicePuncturedDisk := (E.subtype hPunct).trans F
  let J := (retainedSphereHomeomorph j).trans G
  let f : C(StockPants, ℂ) :=
    ⟨fun x => (E (capToRegion j x)).val,
      continuous_subtype_val.comp (E.continuous.comp (capToRegion_cont j))⟩
  refine ⟨J,f,fun _ => rfl,fun x => ?_,fun x => ?_,fun x => ?_⟩
  · exact (retainedSphereHomeomorph_boundary j x).trans
      ((hD (capToRegion j x.val)).trans (hA_boundary _).symm)
  · exact (hE (capToRegion j x) 0).trans (capToRegion_label (nextBoundary_ne j) x)
  · exact (hE (capToRegion j x) 1).trans (capToRegion_label (lastBoundary_ne j) x)

#print axioms stock_retained_pants_end_coordinates

end WP.V5.BoundaryRelabelProposal
