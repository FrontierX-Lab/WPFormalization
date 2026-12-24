import Papers.WP.Proof.Geometry.ActualFiniteCutRelativeCuspCover
import Papers.WP.Proof.Geometry.GenericCuspDirichletStrictFacets

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain Axial.AxisClassification
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)
variable (hf : OrbitSurface.area Δ univ ≠ ⊤)
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))

include hs hd

local notation "Γ" => pieceGroup Δ F z
local notation "o" => finiteCutInteriorCoreCenter Δ F z hz hf
local notation "e" => finiteCutCoreDepth Δ F z hz
local notation "S" => relativeMeetingPrimitiveFinset Δ F z hz hf hs hd

/-- All actual nonidentity active comparison labels on the TRUE whole relative domain
belong to one proved finite set. Strict slack, not a membership iff, excludes high labels. -/
theorem exists_relative_finite_active_decks :
    ∃ G : Finset Γ, 1 ∉ G ∧ ∀ x ∈ relativeFiniteCutDomain Δ F z hz hf,
      ∀ a : Γ, a ≠ 1 → dist x o = dist x (a • o) → a ∈ G := by
  classical
  have hprim (i : S) : i.val ∈ primitiveParabolics Γ :=
    ((mem_relativeMeetingPrimitiveFinset Δ F z hz hf hs hd i.val).mp i.property).1
  choose P q hq hform using (fun i : S => exists_nonzero_parabolic_frame Γ i.val (hprim i))
  have hhigh (i : S) := exists_dirichlet_high_tail_strict_facets_at_depth Γ o e
    (finiteCutCoreDepth_pos Δ F z hz) (finiteCutInteriorCoreCenter_in_core Δ F z hz hf)
    i.val (hprim i) (P i) (q i) (hq i) (hform i)
  choose Y hY W hW hfacets using hhigh
  let K := relativeFiniteCutCoreLift Δ F z hz hf ∪
    ⋃ i : S, cuspLowRectangle (P i) (q i) o (Y i)
  have hK : IsCompact K := (relativeFiniteCutCoreLift_compact Δ F z hz hf hs hd).union
    (isCompact_iUnion fun i => isCompact_cuspLowRectangle (P i) (q i) o (Y i))
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.subset_closedBall_lt 0 o
  let G := ((localMovers Γ o R) ∪
    (Finset.univ.biUnion fun i : S => highTailFacets i.val (W i))).erase 1
  refine ⟨G, Finset.notMem_erase 1 _, ?_⟩
  intro x hx a ha hactive
  apply Finset.mem_erase.mpr
  refine ⟨ha, ?_⟩
  by_cases hxK : x ∈ K
  · apply Finset.mem_union.mpr
    left
    rw [mem_localMovers]
    have hxR : dist x o ≤ R := hKR hxK
    have ht := dist_triangle o x (a • o)
    rw [dist_comm o x, ← hactive] at ht
    linarith
  · apply Finset.mem_union.mpr
    right
    have hxNotCore : ¬ OrbitSurface.projection Γ x ∈ deepParabolicTruncation Γ e := by
      intro hxcore
      apply hxK
      left
      rw [relativeFiniteCutCoreLift_eq]
      exact ⟨hx, hxcore⟩
    have hxthin : OrbitSurface.projection Γ x ∈ parabolicThinPart Γ e := not_not.mp hxNotCore
    obtain ⟨γ, hγ, hxγ⟩ := relative_domain_thin_covered Δ F z hz hf hs hd x hx hxthin
    let i : S := ⟨γ, hγ⟩
    have hxHigh : Y i < ((P i)⁻¹ • x).im := by
      by_contra hn
      apply hxK
      right
      have hxOld : x ∈ closedCuspLift Γ i.val := by
        have he := finiteCutCoreDepth_lt_eighth Δ F z hz
        change dist x ((i.val : SL(2, ℝ)) • x) ≤ 1 / 4
        change dist x ((γ : SL(2, ℝ)) • x) < 2 * e at hxγ
        linarith
      exact mem_iUnion.mpr ⟨i, cell_closedCusp_low_subset_rectangle Γ (P i) i.val (q i)
        (hq i) (hform i) o (Y i) ⟨⟨hx.1, hxOld⟩, le_of_not_gt hn⟩⟩
    have haHigh : a ∈ highTailFacets i.val (W i) := by
      by_contra hn
      have hstrict := ((hfacets i x hxHigh).2 hx.1) a hn
      exact (ne_of_lt hstrict) hactive
    apply Finset.mem_biUnion.mpr
    exact ⟨i, Finset.mem_univ i, haHigh⟩

end WP.Geometry.HyperbolicModel.FiniteCut
