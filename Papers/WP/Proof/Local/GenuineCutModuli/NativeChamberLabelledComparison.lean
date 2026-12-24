import Papers.WP.Proof.Local.GenuineCutModuli.ClosedChamberEnds
import Papers.WP.Proof.Local.GenuineCutModuli.ReferenceCompactEndPermutation
import Papers.WP.Proof.Local.MarkedReference.ActualMatchedClosedEnds

/-! Two same-type actual cut chambers admit any prescribed boundary
matching, using the fixed original cusp-truncated reference compact model. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

open Set Function _root_.Topology
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Local.MarkedReference

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.Geometry.HyperbolicCusps PhysicalCuspLabels
open WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Topology.StandardOrientable

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F) (hf : OrbitSurface.area Δ univ ≠ ⊤)
  (G : Subgroup SL(2, ℝ)) [DiscreteTopology G] [IsCancelSMul G ℍ]
  (hG : OrbitSurface.area G univ ≠ ⊤) (d : ℝ) (hd0 : 0 < d) (hd1 : d < 1/4)

local notation "D" => pieceGroup Δ F z
local notation "K₀" => deepParabolicTruncation G d
local notation "M₀" => coreBoundary G d
local notation "K" => finiteCutCompactCore Δ F z hz
local notation "M" => markedCoreBoundary Δ F hs hd z hz hf
local notation "J" => markedIndex Δ F z
local notation "S" => actualClosedCuspCylinders G d hd0 hd1
local notation "T" => actualTargetClosedCylinderEnds Δ F hs hd z hz

include hG hd0 hd1

/-- A pair-model comparison has the exact original reference horocycle
and intrinsic target attaching label at every point of its compact carrier. -/
theorem actual_compact_pair_comparison_neck_labels {g n : ℕ}
    (P : PairModel K₀ M₀ g n) (Q : PairModel K M g n) :
    ∃ (ε : ParabolicCuspClass G ≃ J) (h : K₀ ≃ₜ K),
      ∀ c : ParabolicCuspClass G, ∀ p : K₀,
        p.val ∈ frontier (cuspClassRegionAt G d c) ↔
          ∃ hb : h p ∈ M, markedBoundaryComponents Δ F hs hd z hz hf
            (ConnectedComponents.mk (⟨h p,hb⟩ : M)) = ε c := by
  obtain ⟨ε,θ,H,hCore,hEnds⟩ :=
    actual_matching_core_pairs_extend Δ F hs hd z hz hf G hG d hd0 hd1 P Q
  let h := P.homeomorph.trans Q.homeomorph.symm
  refine ⟨ε,h,fun c p => ?_⟩
  have hR : p.val ∈ (S).ends c ↔ p.val ∈ frontier (cuspClassRegionAt G d c) := by
    change p.val ∈ closure (cuspClassRegionAt G d c) ↔ _
    rw [(isOpen_cuspClassRegionAt G d c).frontier_eq]
    have hp := p.property
    change p.val ∉ parabolicThinPart G d at hp
    rw [parabolicThinPart_eq_cuspClassRegions] at hp
    exact ⟨fun hp' => ⟨hp',fun h => hp (mem_iUnion.mpr ⟨c,h⟩)⟩,fun hp' => hp'.1⟩
  rw [← hR,← actualTargetClosedEnd_attach_label Δ F hs hd z hz hf]
  change p.val ∈ (S).ends c ↔
    (actualTargetCompactHomeomorph Δ F z hz (h p)).val ∈ ((T).reindex ε).ends c
  rw [← hCore p]
  constructor
  · intro hp
    have hEq := hEnds c ⟨p.val,hp⟩
    rw [hEq]
    exact (((S).extendAngle ((T).reindex ε) θ c) ⟨p.val,hp⟩).property
  · intro hp
    obtain ⟨x,hx⟩ := ((S).extendAngle ((T).reindex ε) θ c).surjective ⟨H p.val,hp⟩
    have hh : x.val = p.val := H.injective ((hEnds c x).trans (congrArg Subtype.val hx))
    exact hh ▸ x.property

variable (Λ : Subgroup SL(2, ℝ)) [DiscreteTopology Λ] [IsCancelSMul Λ ℍ]
  (F' : Finset (Classes.Primitive Λ))
  (hs' : ∀ c ∈ F', InjOn (OrbitSurface.projection Λ ∘ (Classes.representative Λ c).axis)
    (Ico 0 (Classes.length Λ c)))
  (hd' : ∀ c ∈ F', ∀ d ∈ F', c ≠ d → Disjoint (Classes.trace Λ c) (Classes.trace Λ d))
  (z' : ℍ) (hz' : z' ∈ cutOpen Λ F') (hf' : OrbitSurface.area Λ univ ≠ ⊤)

local notation "D'" => pieceGroup Λ F' z'
local notation "K'" => finiteCutCompactCore Λ F' z' hz'
local notation "M'" => markedCoreBoundary Λ F' hs' hd' z' hz' hf'
local notation "J'" => markedIndex Λ F' z'

/-- The actual marked comparisons to the same reference compact pair can
be joined with any prescribed boundary-label bijection. -/
theorem actual_compact_chambers_homeomorph_prescribed_labels {g n : ℕ}
    (P : PairModel K₀ M₀ g n) (Q : PairModel K M g n) (Q' : PairModel K' M' g n)
    (hdF : d < fillCut) (β : J ≃ J') :
    ∃ h : K ≃ₜ K', ∀ i : J, ∀ p : K,
      (∃ hb : p ∈ M, markedBoundaryComponents Δ F hs hd z hz hf
        (ConnectedComponents.mk (⟨p,hb⟩ : M)) = i) ↔
      (∃ hb : h p ∈ M', markedBoundaryComponents Λ F' hs' hd' z' hz' hf'
        (ConnectedComponents.mk (⟨h p,hb⟩ : M')) = β i) := by
  obtain ⟨ε,E,hE⟩ :=
    actual_compact_pair_comparison_neck_labels Δ F hs hd z hz hf G hG d hd0 hd1 P Q
  obtain ⟨ε',E',hE'⟩ :=
    actual_compact_pair_comparison_neck_labels Λ F' hs' hd' z' hz' hf' G hG d hd0 hd1 P Q'
  let σ := ε.trans (β.trans ε'.symm)
  obtain ⟨H,hH⟩ := exists_reference_compact_core_end_permutation G hG d hd0 hdF σ
  refine ⟨E.symm.trans (H.trans E'),fun i p => ?_⟩
  let c := ε.symm i
  let q := E.symm p
  have h₁ := hE c q
  rw [show ε c = i from ε.apply_symm_apply i,show E q = p from E.apply_symm_apply p] at h₁
  have h₂ := hE' (σ c) (H q)
  have hσ : ε' (σ c) = β i := by
    change ε' (ε'.symm (β (ε (ε.symm i)))) = _
    rw [ε'.apply_symm_apply,ε.apply_symm_apply]
  rw [hσ] at h₂
  have hI : q.val ∈ frontier (cuspClassRegionAt G d c) ↔
      (H q).val ∈ frontier (cuspClassRegionAt G d (σ c)) := by
    change q ∈ {q : K₀ | q.val ∈ frontier (cuspClassRegionAt G d c)} ↔
      H q ∈ {q : K₀ | q.val ∈ frontier (cuspClassRegionAt G d (σ c))}
    rw [← hH c,H.injective.mem_set_image]
  exact h₁.symm.trans (hI.trans h₂)

/-- The whole literal closed chambers can be compared with any prescribed
matching of their actual physical boundaries and actual cusp ends. -/
theorem native_closed_chambers_homeomorph_prescribed_labels {g n : ℕ}
    (P : PairModel K₀ M₀ g n) (Q : PairModel K M g n) (Q' : PairModel K' M' g n)
    (hdF : d < fillCut) (β : J ≃ J')
    (hβ : β '' range (Sum.inr : ParabolicCuspClass D → J) =
      range (Sum.inr : ParabolicCuspClass D' → J')) :
    ∃ (h : K ≃ₜ K') (f : Space D (pieceDomain Δ F z) ≃ₜ Space D' (pieceDomain Λ F' z')),
      (∀ p : K, (f p.val).val = (h p).val.val) ∧
      ∀ i : J, ∀ p : K,
        (∃ hb : p ∈ M, markedBoundaryComponents Δ F hs hd z hz hf
          (ConnectedComponents.mk (⟨p,hb⟩ : M)) = i) ↔
        (∃ hb : h p ∈ M', markedBoundaryComponents Λ F' hs' hd' z' hz' hf'
          (ConnectedComponents.mk (⟨h p,hb⟩ : M')) = β i) := by
  obtain ⟨h,hLabels⟩ := actual_compact_chambers_homeomorph_prescribed_labels
    Δ F hs hd z hz hf G hG d hd0 hd1 Λ F' hs' hd' z' hz' hf' P Q Q' hdF β
  obtain ⟨f,hf⟩ := native_closed_chambers_homeomorph_of_compact_labels
    Δ F hs hd z hz hf Λ F' hs' hd' z' hz' hf' β hβ h hLabels
  exact ⟨h,f,hf,hLabels⟩

end WP.V5.Local.MarkedReference
