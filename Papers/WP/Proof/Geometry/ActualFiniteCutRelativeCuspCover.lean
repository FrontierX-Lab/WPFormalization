import Papers.WP.Proof.Geometry.ActualFiniteCutMeetingCuspLifts
import Papers.WP.Proof.Geometry.CompactCuspLowStrips

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain Axial.AxisClassification
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)

/-- The unchanged core depth is strictly below one eighth, allowing the old larger
compact low rectangles to cover its smaller actual closed horoball strips. -/
lemma finiteCutCoreDepth_lt_eighth : finiteCutCoreDepth Δ F z hz < 1 / 8 := by
  exact (finiteCutCoreDepth_le_tail Δ F z hz).trans_lt (by
    have hh := finiteCutCuspDepth_lt_quarter Δ F z hz
    linarith)

variable (hf : OrbitSurface.area Δ univ ≠ ⊤)
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))

local notation "Γ" => pieceGroup Δ F z
local notation "o" => finiteCutInteriorCoreCenter Δ F z hz hf
local notation "e" => finiteCutCoreDepth Δ F z hz
local notation "S" => relativeMeetingPrimitiveFinset Δ F z hz hf hs hd

/-- Only proved real meeting matrices are used. Their original signed frames, finite
high comparisons and compact low rectangles give whole coverage of the TRUE relative domain. -/
theorem exists_relative_finiteCut_compact_low_cusp_cover :
    ∃ (P : S → SL(2, ℝ)) (q Y : S → ℝ) (Fhigh : S → Finset Γ),
      (∀ i : S, q i ≠ 0 ∧
        (inFrame (P i) (i.val : SL(2, ℝ)) = unipotent (q i) ∨
          inFrame (P i) (i.val : SL(2, ℝ)) = -unipotent (q i)) ∧
        |q i| / (2 * Real.sinh e) < Y i ∧
        ∀ x : ℍ, Y i < ((P i)⁻¹ • x).im →
          (x ∈ relativeFiniteCutDomain Δ F z hz hf ↔ x ∈ pieceDomain Δ F z ∧
            ∀ a ∈ Fhigh i, dist x o ≤ dist x (a • o))) ∧
      ∃ K : Set ℍ, IsCompact K ∧ ∃ R : ℝ, 0 < R ∧ K ⊆ closedBall o R ∧
        relativeFiniteCutCoreLift Δ F z hz hf ⊆ K ∧
        (∀ i : S, relativeFiniteCutDomain Δ F z hz hf ∩ closedCuspLiftAtDepth Γ i.val e ∩
          {x : ℍ | ((P i)⁻¹ • x).im ≤ Y i} ⊆ K) ∧
        relativeFiniteCutDomain Δ F z hz hf ⊆ K ∪
          ⋃ i : S, {x : ℍ | Y i < ((P i)⁻¹ • x).im} := by
  classical
  have hprim (i : S) : i.val ∈ primitiveParabolics Γ :=
    ((mem_relativeMeetingPrimitiveFinset Δ F z hz hf hs hd i.val).mp i.property).1
  choose P q hq hform using (fun i : S => exists_nonzero_parabolic_frame Γ i.val (hprim i))
  have hhigh (i : S) := exists_dirichlet_high_tail_facets_at_depth Γ o e
    (finiteCutCoreDepth_pos Δ F z hz) (finiteCutInteriorCoreCenter_in_core Δ F z hz hf)
    i.val (hprim i) (P i) (q i) (hq i) (hform i)
  choose Y hY Fhigh hfacets using hhigh
  let K := relativeFiniteCutCoreLift Δ F z hz hf ∪
    ⋃ i : S, cuspLowRectangle (P i) (q i) o (Y i)
  have hK : IsCompact K := (relativeFiniteCutCoreLift_compact Δ F z hz hf hs hd).union
    (isCompact_iUnion fun i => isCompact_cuspLowRectangle (P i) (q i) o (Y i))
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.subset_closedBall_lt 0 o
  refine ⟨P, q, Y, Fhigh, ?_, K, hK, R, hR, hKR, (fun _ hx => Or.inl hx), ?_, ?_⟩
  · intro i
    refine ⟨hq i, hform i, hY i, ?_⟩
    intro x hx
    change (x ∈ dirichletCell Γ o ∧ x ∈ pieceDomain Δ F z) ↔ _
    rw [hfacets i x hx, and_comm]
  · intro i x hx
    have hxOld : x ∈ closedCuspLift Γ i.val := by
      have he := finiteCutCoreDepth_lt_eighth Δ F z hz
      change dist x ((i.val : SL(2, ℝ)) • x) ≤ 1 / 4
      have hh : dist x ((i.val : SL(2, ℝ)) • x) ≤ 2 * e := hx.1.2
      linarith
    have hr := cell_closedCusp_low_subset_rectangle Γ (P i) i.val (q i) (hq i) (hform i) o
      (Y i) ⟨⟨hx.1.1.1, hxOld⟩, hx.2⟩
    exact Or.inr (mem_iUnion.mpr ⟨i, hr⟩)
  · intro x hx
    by_cases hxCore : OrbitSurface.projection Γ x ∈ deepParabolicTruncation Γ e
    · left
      left
      rw [relativeFiniteCutCoreLift_eq]
      exact ⟨hx, hxCore⟩
    · have hxThin : OrbitSurface.projection Γ x ∈ parabolicThinPart Γ e := not_not.mp hxCore
      obtain ⟨γ, hγ, hxγ⟩ := relative_domain_thin_covered Δ F z hz hf hs hd x hx hxThin
      let i : S := ⟨γ, hγ⟩
      by_cases hYx : Y i < ((P i)⁻¹ • x).im
      · exact Or.inr (mem_iUnion.mpr ⟨i, hYx⟩)
      · left
        right
        have hxOld : x ∈ closedCuspLift Γ i.val := by
          have he := finiteCutCoreDepth_lt_eighth Δ F z hz
          change dist x ((i.val : SL(2, ℝ)) • x) ≤ 1 / 4
          change dist x ((γ : SL(2, ℝ)) • x) < 2 * e at hxγ
          linarith
        exact mem_iUnion.mpr ⟨i, cell_closedCusp_low_subset_rectangle Γ
          (P i) i.val (q i) (hq i) (hform i) o (Y i)
          ⟨⟨hx.1, hxOld⟩, le_of_not_gt hYx⟩⟩

end WP.Geometry.HyperbolicModel.FiniteCut
