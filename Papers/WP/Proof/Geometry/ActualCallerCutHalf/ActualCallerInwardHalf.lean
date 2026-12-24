import Papers.WP.Proof.Geometry.ActualCutCollarSide.ActualFermiHalfBoundary

/-! A real frontier point, rather than a prescribed side, selects an inward
physical half in the caller's SAME genuine cut component. -/

noncomputable section

open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut Axial
open Axial.Classification

theorem actualPrimitiveFermiChart_zero_iff_axis (Gamma : Subgroup SL(2, ℝ))
    [IsCancelSMul Gamma ℍ] (c : Classes.Primitive Gamma) (x : ℍ) :
    (actualPrimitiveFermiChart Gamma c x).1 = 0 ↔
      x ∈ range (Classes.representative Gamma c).axis := by
  let u := Classes.representative Gamma c
  let gamma := (deckEquiv Gamma).symm u.deck
  have hdeck : u.deck = deckEquiv Gamma gamma :=
    ((deckEquiv Gamma).apply_symm_apply u.deck).symm
  have hgamma := representedAxis_hyperbolic Gamma u gamma hdeck
  constructor
  · intro hx
    apply (u.isometry.isClosedEmbedding.isClosed_range.mem_iff_infDist_zero (range_nonempty _)).mpr
    rw [representedAxis_range_eq Gamma u gamma hgamma hdeck, actual_upstairs_distance_Fermi]
    exact abs_eq_zero.mpr hx
  · rintro ⟨t, rfl⟩
    exact actualPrimitiveFermiChart_axis_zero Gamma c t

theorem actual_Fermi_band_in_caller_piece (Gamma : Subgroup SL(2, ℝ))
    (F : Finset (Classes.Primitive Gamma)) (z : ℍ) (e : ℍ ≃ₜ Plane)
    (lo hi : ℝ) (hlt : lo < hi)
    (hcut : e.symm '' (Ioo lo hi ×ˢ (univ : Set ℝ)) ⊆ cutOpen Gamma F)
    (p : ℍ) (hp : p ∈ e.symm '' (Ioo lo hi ×ˢ (univ : Set ℝ)))
    (hpc : p ∈ cutComponent Gamma F z) :
    e.symm ((lo + hi) / 2, 0) ∈ cutComponent Gamma F z ∧
      e.symm '' (Icc lo hi ×ˢ (univ : Set ℝ)) ⊆ pieceDomain Gamma F z := by
  let H := e.symm '' (Ioo lo hi ×ˢ (univ : Set ℝ))
  have hconn : IsPreconnected H :=
    (isPreconnected_Ioo.prod isPreconnected_univ).image _ e.symm.continuous.continuousOn
  have hcomp : H ⊆ cutComponent Gamma F z := by
    have hh := hconn.subset_connectedComponentIn hp hcut
    change H ⊆ cutComponent Gamma F p at hh
    rwa [← cutComponent_eq_of_mem Gamma F z p hpc] at hh
  have hmid : e.symm ((lo + hi) / 2, 0) ∈ cutComponent Gamma F z :=
    hcomp ⟨((lo + hi) / 2, 0),
      ⟨by constructor <;> linarith, mem_univ _⟩, rfl⟩
  have hD : pieceDomain Gamma F (e.symm ((lo + hi) / 2, 0)) = pieceDomain Gamma F z := by
    unfold pieceDomain
    rw [← cutComponent_eq_of_mem Gamma F z _ hmid]
  have hh := (actual_Fermi_closed_band_in_pieceDomain Gamma F e lo hi hlt hcut).2
  rw [hD] at hh
  exact ⟨hmid, hh⟩

theorem actual_Fermi_frontier_inward_half (Gamma : Subgroup SL(2, ℝ))
    (F : Finset (Classes.Primitive Gamma)) (z : ℍ) (e : ℍ ≃ₜ Plane)
    (R : ℝ) (hR : 0 < R)
    (hcut : ∀ p : Plane, |p.1| < R → p.1 ≠ 0 → e.symm p ∈ cutOpen Gamma F)
    (haxis : ∀ x : ℍ, (e x).1 = 0 → x ∈ upstairsCut Gamma F)
    (x : ℍ) (hx : x ∈ frontier (pieceDomain Gamma F z)) (hxzero : (e x).1 = 0) :
    (e.symm (R / 2, 0) ∈ cutComponent Gamma F z ∧
      e.symm '' (Icc 0 R ×ˢ (univ : Set ℝ)) ⊆ pieceDomain Gamma F z) ∨
    (e.symm (-R / 2, 0) ∈ cutComponent Gamma F z ∧
      e.symm '' (Icc (-R) 0 ×ˢ (univ : Set ℝ)) ⊆ pieceDomain Gamma F z) := by
  let B : Set ℍ := {y | |(e y).1| < R}
  have hB : IsOpen B := isOpen_lt
    ((continuous_fst.comp e.continuous).abs) continuous_const
  have hxB : x ∈ B := by change |(e x).1| < R; rwa [hxzero, abs_zero]
  have hxcl : x ∈ closure (cutComponent Gamma F z) := by
    simpa only [pieceDomain, closure_closure] using hx.1
  obtain ⟨p, hpB, hpc⟩ := mem_closure_iff.mp hxcl B hB hxB
  change |(e p).1| < R at hpB
  have hpzero : (e p).1 ≠ 0 := by
    intro hp0
    exact (cutComponent_subset Gamma F z hpc) (haxis p hp0)
  rcases lt_or_gt_of_ne hpzero with hneg | hpos
  · have hcutN : e.symm '' (Ioo (-R) 0 ×ˢ (univ : Set ℝ)) ⊆ cutOpen Gamma F := by
      rintro y ⟨q, hq, rfl⟩
      apply hcut q
      · rw [abs_of_neg hq.1.2]
        linarith [hq.1.1]
      · exact hq.1.2.ne
    have hpN : p ∈ e.symm '' (Ioo (-R) 0 ×ˢ (univ : Set ℝ)) := by
      refine ⟨e p, ⟨⟨?_, hneg⟩, mem_univ _⟩, e.symm_apply_apply p⟩
      rw [abs_of_neg hneg] at hpB
      linarith
    right
    simpa only [add_zero] using actual_Fermi_band_in_caller_piece Gamma F z e (-R) 0
      (by linarith) hcutN p hpN hpc
  · have hcutP : e.symm '' (Ioo 0 R ×ˢ (univ : Set ℝ)) ⊆ cutOpen Gamma F := by
      rintro y ⟨q, hq, rfl⟩
      apply hcut q
      · rw [abs_of_pos hq.1.1]
        exact hq.1.2
      · exact hq.1.1.ne'
    have hpP : p ∈ e.symm '' (Ioo 0 R ×ˢ (univ : Set ℝ)) := by
      refine ⟨e p, ⟨⟨hpos, ?_⟩, mem_univ _⟩, e.symm_apply_apply p⟩
      rwa [abs_of_pos hpos] at hpB
    left
    simpa only [zero_add] using actual_Fermi_band_in_caller_piece Gamma F z e 0 R hR
      hcutP p hpP hpc

theorem actual_original_boundary_inward_half (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))
    (c : Classes.Primitive Gamma) (hc : c ∈ F) (z : ℍ)
    (hfrontier : range (Classes.representative Gamma c).axis ⊆ frontier (pieceDomain Gamma F z))
    (R : ℝ) (hR : 0 < R)
    (hwidth : R ≤ Real.arsinh (1 / Real.sinh (Classes.length Gamma c / 2))) :
    let e := actualPrimitiveFermiChart Gamma c
    (e.symm (R / 2, 0) ∈ cutComponent Gamma F z ∧
      e.symm '' (Icc 0 R ×ˢ (univ : Set ℝ)) ⊆ pieceDomain Gamma F z) ∨
    (e.symm (-R / 2, 0) ∈ cutComponent Gamma F z ∧
      e.symm '' (Icc (-R) 0 ×ˢ (univ : Set ℝ)) ⊆ pieceDomain Gamma F z) := by
  apply actual_Fermi_frontier_inward_half Gamma F z (actualPrimitiveFermiChart Gamma c) R hR
  · intro p hp hp0
    exact actual_class_collar_side_mem_cutOpen Gamma F hs hd c hc p (hp.trans_le hwidth) hp0
  · intro y hy
    exact ⟨c, hc, ⟨y, (actualPrimitiveFermiChart_zero_iff_axis Gamma c y).mp hy, rfl⟩⟩
  · exact hfrontier (mem_range_self 0)
  · exact actualPrimitiveFermiChart_axis_zero Gamma c 0

end WP.V5.Stage1.FermiCollar
