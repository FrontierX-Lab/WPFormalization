import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Algebra.ContinuousAffineMap
import Mathlib.Analysis.Normed.Module.Basic

noncomputable section
open Set

namespace WP.Geometry.RelativeSupportingHalfplanes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*}

/-- Relative closedness and a genuine frontier cover suffice; S itself need not be convex.
The closure/frontier hypotheses are restricted to D, so ideal boundary points are irrelevant. -/
theorem eq_inter_halfspaces_of_frontier (D S : Set E) (z : E)
    (ℓ : ι → E →ᴬ[ℝ] ℝ) (hD : Convex ℝ D) (hSD : S ⊆ D)
    (hclosed : D ∩ closure S ⊆ S) (hz : z ∈ S)
    (hsupport : ∀ i, ∀ x ∈ S, ℓ i x ≤ 0) (hstrict : ∀ i, ℓ i z < 0)
    (hfront : D ∩ frontier S ⊆ ⋃ i, {x | ℓ i x = 0}) :
    S = D ∩ ⋂ i, {x | ℓ i x ≤ 0} := by
  let V : Set E := D ∩ ⋂ i, {x | ℓ i x < 0}
  have hV : Convex ℝ V := hD.inter (convex_iInter fun i =>
    (convex_Iio (0 : ℝ)).affine_preimage (ℓ i).toAffineMap)
  have hzV : z ∈ V := ⟨hSD hz, mem_iInter.mpr hstrict⟩
  have hnotfront (x : E) (hx : x ∈ V) : x ∉ frontier S := by
    intro hxf
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hfront ⟨hx.1, hxf⟩)
    exact (ne_of_lt (mem_iInter.mp hx.2 i)) hi
  have hzint : z ∈ interior S :=
    (mem_interior_iff_notMem_frontier hz).mpr (hnotfront z hzV)
  have hVS : V ⊆ interior S :=
    hV.isPreconnected.subset_of_closure_inter_subset isOpen_interior ⟨z, hzV, hzint⟩ (by
      intro x hx
      have hxs : x ∈ S := hclosed ⟨hx.2.1, closure_mono interior_subset hx.1⟩
      exact (mem_interior_iff_notMem_frontier hxs).mpr (hnotfront x hx.2))
  apply Subset.antisymm
  · intro x hx
    exact ⟨hSD hx, mem_iInter.mpr fun i => hsupport i x hx⟩
  · intro x hx
    have hseg : openSegment ℝ z x ⊆ V := by
      intro y hy
      refine ⟨hD.openSegment_subset (hSD hz) hx.1 hy, ?_⟩
      rw [openSegment_eq_image_lineMap] at hy
      obtain ⟨t, ht, rfl⟩ := hy
      apply mem_iInter.mpr
      intro i
      change ℓ i (AffineMap.lineMap z x t) < 0
      rw [(ℓ i).apply_lineMap, AffineMap.lineMap_apply_ring]
      have hleft : (1 - t) * ℓ i z < 0 :=
        mul_neg_of_pos_of_neg (sub_pos.mpr ht.2) (hstrict i)
      have hright : t * ℓ i x ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos ht.1.le (mem_iInter.mp hx.2 i)
      linarith
    have hxV : x ∈ closure V := closure_mono hseg
      (segment_subset_closure_openSegment (right_mem_segment ℝ z x))
    exact hclosed ⟨hx.1, closure_mono (hVS.trans interior_subset) hxV⟩

/-- Finite supporting functions, with closedness and frontier in the actual ambient subtype D. -/
theorem eq_inter_finite_halfspaces_of_relative_frontier (D S : Set E) (z : E)
    (F : Finset ι) (ℓ : ι → E →ᴬ[ℝ] ℝ) (hDo : IsOpen D) (hD : Convex ℝ D)
    (hSD : S ⊆ D) (hclosed : IsClosed ((Subtype.val : D → E) ⁻¹' S)) (hz : z ∈ S)
    (hsupport : ∀ i ∈ F, ∀ x ∈ S, ℓ i x ≤ 0) (hstrict : ∀ i ∈ F, ℓ i z < 0)
    (hfront : ∀ p : D, p ∈ frontier ((Subtype.val : D → E) ⁻¹' S) →
      ∃ i ∈ F, ℓ i p.val = 0) :
    S = D ∩ ⋂ i ∈ F, {x | ℓ i x ≤ 0} := by
  have hcl : D ∩ closure S ⊆ S := by
    have h := isClosed_preimage_val.mp hclosed
    simpa only [inter_eq_right.mpr hSD] using h
  have hfr : D ∩ frontier S ⊆ ⋃ i : F, {x | ℓ i.val x = 0} := by
    rintro x ⟨hxD, hxf⟩
    have hxrel : (⟨x, hxD⟩ : D) ∈ frontier ((Subtype.val : D → E) ⁻¹' S) := by
      rw [← hDo.isOpenMap_subtype_val.preimage_frontier_eq_frontier_preimage
        continuous_subtype_val S]
      exact hxf
    obtain ⟨i, hi, hix⟩ := hfront ⟨x, hxD⟩ hxrel
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hix⟩
  calc
    S = D ∩ ⋂ i : F, {x | ℓ i.val x ≤ 0} :=
      eq_inter_halfspaces_of_frontier D S z (fun i : F => ℓ i.val) hD hSD hcl hz
        (fun i => hsupport i.val i.property) (fun i => hstrict i.val i.property) hfr
    _ = D ∩ ⋂ i ∈ F, {x | ℓ i x ≤ 0} := by ext x; simp

end WP.Geometry.RelativeSupportingHalfplanes
