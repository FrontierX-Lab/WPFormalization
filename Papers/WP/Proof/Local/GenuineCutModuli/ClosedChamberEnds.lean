import Papers.WP.Proof.Local.MarkedReference.ActualTargetAttachingLabels
import Papers.WP.Proof.Topology.ClosedCylinderEnds

/-! The whole native closed chamber consists of its compact marked core and
its complete intrinsic cusp ends. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.Topology

/-- A compatible compact-core homeomorphism extends over every chosen
collection of the same named closed ends. It preserves the original
compact-core map and its attaching circles. -/
theorem coreAndSelectedClosedCylinders_homeomorph_matching_attach
    {I X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Finite I]
    {K : Set X} {L : Set Y} {A B : I → Type*}
    [∀ i, TopologicalSpace (A i)] [∀ i, TopologicalSpace (B i)]
    (S : ClosedCylinderEnds K A) (T : ClosedCylinderEnds L B)
    (hK : IsClosed K) (hL : IsClosed L) (h : K ≃ₜ L)
    (hMatches : ∀ i p, p.val ∈ S.ends i ↔ (h p).val ∈ T.ends i) (U : Set I) :
    ∃ F : ↥(K ∪ ⋃ i ∈ U, (S).ends i) ≃ₜ ↥(L ∪ ⋃ i ∈ U, T.ends i),
      ∀ x : K, (F ⟨x.val, Or.inl x.property⟩).val = (h x).val := by
  obtain ⟨θ, F, hCore, hEnd⟩ := coreAndClosedCylinders_homeomorph_matching_attach S T hK hL h hMatches
  have hCore' (x : X) : x ∈ K ↔ F x ∈ L := by
    constructor
    · intro hx
      exact hCore ⟨x, hx⟩ ▸ (h ⟨x, hx⟩).property
    · intro hx
      let y := h.symm ⟨F x, hx⟩
      have hY : F y.val = F x := (hCore y).trans (congrArg Subtype.val (h.apply_symm_apply ⟨F x, hx⟩))
      exact F.injective hY ▸ y.property
  have hEnd' (i : I) (x : X) : x ∈ S.ends i ↔ F x ∈ T.ends i := by
    constructor
    · intro hx
      exact hEnd i ⟨x, hx⟩ ▸ (S.extendAngle T θ i ⟨x, hx⟩).property
    · intro hx
      let e := S.extendAngle T θ i
      let y := e.symm ⟨F x, hx⟩
      have hY : F y.val = F x := (hEnd i y).trans (congrArg Subtype.val (e.apply_symm_apply ⟨F x, hx⟩))
      exact F.injective hY ▸ y.property
  have hU (x : X) : x ∈ K ∪ ⋃ i ∈ U, (S).ends i ↔ F x ∈ L ∪ ⋃ i ∈ U, T.ends i := by
    simp only [mem_union, mem_iUnion, hCore' x, hEnd' _ x]
  exact ⟨F.subtype hU, fun x => hCore x⟩

/-- Reindexing the actual closed ends by their labels transports the corresponding
selected region, while retaining the specified compact-core map. -/
theorem coreAndSelectedClosedCylinders_homeomorph_reindex
    {I I' X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Finite I]
    {K : Set X} {L : Set Y} {A : I → Type*} {B : I' → Type*}
    [∀ i, TopologicalSpace (A i)] [∀ i, TopologicalSpace (B i)]
    (S : ClosedCylinderEnds K A) (T : ClosedCylinderEnds L B)
    (e : I ≃ I') (U : Set I) (V : Set I') (he : e '' U = V)
    (hK : IsClosed K) (hL : IsClosed L) (h : K ≃ₜ L)
    (hMatches : ∀ i p, p.val ∈ S.ends i ↔ (h p).val ∈ T.ends (e i)) :
    ∃ F : ↥(K ∪ ⋃ i ∈ U, S.ends i) ≃ₜ ↥(L ∪ ⋃ i ∈ V, T.ends i),
      ∀ x : K, (F ⟨x.val, Or.inl x.property⟩).val = (h x).val := by
  obtain ⟨F, hF⟩ := coreAndSelectedClosedCylinders_homeomorph_matching_attach
    S (T.reindex e) hK hL h hMatches U
  have hSet : L ∪ ⋃ i ∈ U, (T.reindex e).ends i = L ∪ ⋃ i ∈ V, T.ends i := by
    apply congrArg (L ∪ ·)
    ext y
    constructor
    · intro hy
      obtain ⟨i, hi, hiy⟩ := mem_iUnion₂.mp hy
      exact mem_iUnion₂.mpr ⟨e i, he ▸ ⟨i, hi, rfl⟩, hiy⟩
    · intro hy
      obtain ⟨j, hj, hjy⟩ := mem_iUnion₂.mp hy
      obtain ⟨i, hi, rfl⟩ := he.symm ▸ hj
      exact mem_iUnion₂.mpr ⟨i, hi, hjy⟩
  exact ⟨F.trans (Homeomorph.setCongr hSet), hF⟩

end WP.Topology

namespace WP.V5.Local.MarkedReference

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicCusps.DepthTransport WP.Topology
open PrimitiveAxisBridge FiniteCut PhysicalCuspLabels
open WP.V5.Stage1.MarkedQuotientTransport

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (F : Finset (Classes.Primitive Δ))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "D" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "S" => actualTargetClosedCylinderEnds Δ F hs hd z hz

/-- The exact closed native piece is its compact portion together with the
actual intrinsic cusp cylinders. The funnel attaching circles already lie
in the compact portion. -/
theorem native_closed_chamber_eq_compact_and_cusps :
    imageDomain D C = actualTargetCompactSet Δ F z hz ∪
      ⋃ i ∈ Set.range (Sum.inr : ParabolicCuspClass D → markedIndex Δ F z), (S).ends i := by
  ext x
  constructor
  · intro hx
    by_cases hThin : x ∈ deepParabolicTruncation D (finiteCutCoreDepth Δ F z hz)
    · exact Or.inl ⟨hx, hThin⟩
    · right
      have hxThin : x ∈ parabolicThinPart D (finiteCutCoreDepth Δ F z hz) := not_not.mp hThin
      rw [parabolicThinPart_eq_cuspClassRegions] at hxThin
      obtain ⟨j, hj⟩ := mem_iUnion.mp hxThin
      exact mem_iUnion₂.mpr ⟨Sum.inr j, ⟨j, rfl⟩, subset_closure hj⟩
  · rintro (hK | hE)
    · exact hK.1
    · obtain ⟨_, ⟨j, rfl⟩, hj⟩ := mem_iUnion₂.mp hE
      change x ∈ closure (cuspClassRegionAt D (finiteCutCoreDepth Δ F z hz) j) at hj
      have hMono := classRegion_mono D (finiteCutCoreDepth Δ F z hz) (finiteCutDepthSupport Δ F z hz)
        (finiteCutDepthSupport_bounds Δ F z hz).2.1.le j
      exact interior_subset (((closure_mono hMono).trans ((finiteCut_depth_support_inside Δ F z hz j).trans
        (componentOrbitImage_eq_domain_interior Δ F z hz).subset)) hj)

/-- A native chamber with its actual cusp selection is homeomorphic to the
corresponding closed-end restriction of the original marked core model. -/
def native_closed_chamber_compact_and_cusps_homeomorph :
    Space D C ≃ₜ ↥(actualTargetCompactSet Δ F z hz ∪
      ⋃ i ∈ Set.range (Sum.inr : ParabolicCuspClass D → markedIndex Δ F z), (S).ends i) :=
  Homeomorph.setCongr (native_closed_chamber_eq_compact_and_cusps Δ F hs hd z hz)

section TwoNativeChambers

variable (hf : OrbitSurface.area Δ univ ≠ ⊤)
    (Λ : Subgroup SL(2, ℝ)) [DiscreteTopology Λ] [IsCancelSMul Λ ℍ]
    (F' : Finset (Classes.Primitive Λ))
    (hs' : ∀ c ∈ F', InjOn (OrbitSurface.projection Λ ∘ (Classes.representative Λ c).axis)
      (Ico 0 (Classes.length Λ c)))
    (hd' : ∀ c ∈ F', ∀ d ∈ F', c ≠ d → Disjoint (Classes.trace Λ c) (Classes.trace Λ d))
    (z' : ℍ) (hz' : z' ∈ cutOpen Λ F') (hf' : OrbitSurface.area Λ univ ≠ ⊤)

local notation "K" => finiteCutCompactCore Δ F z hz
local notation "K'" => finiteCutCompactCore Λ F' z' hz'
local notation "M" => markedCoreBoundary Δ F hs hd z hz hf
local notation "M'" => markedCoreBoundary Λ F' hs' hd' z' hz' hf'
local notation "D'" => pieceGroup Λ F' z'
local notation "C'" => pieceDomain Λ F' z'
local notation "S'" => actualTargetClosedCylinderEnds Λ F' hs' hd' z' hz'
local notation "I" => markedIndex Δ F z
local notation "I'" => markedIndex Λ F' z'
local notation "U" => Set.range (Sum.inr : ParabolicCuspClass D → I)
local notation "U'" => Set.range (Sum.inr : ParabolicCuspClass D' → I')

/-- Glue two exact labelled compact native chambers along their named cusp
ends. Physical boundary circles stay at their original attaching circles. -/
theorem native_closed_chambers_homeomorph_of_compact_labels
    (e : I ≃ I') (he : e '' U = U') (h : K ≃ₜ K')
    (hLabels : ∀ i (p : K),
      (∃ hb : p ∈ M, markedBoundaryComponents Δ F hs hd z hz hf
        (ConnectedComponents.mk (⟨p, hb⟩ : M)) = i) ↔
      (∃ hb : h p ∈ M', markedBoundaryComponents Λ F' hs' hd' z' hz' hf'
        (ConnectedComponents.mk (⟨h p, hb⟩ : M')) = e i)) :
    ∃ f : Space D C ≃ₜ Space D' C', ∀ p : K, (f p.val).val = (h p).val.val := by
  let : Finite (ConnectedComponents (boundary D C)) := finite_cut_boundary_components Δ F hs hd z hz
  let : Finite (ParabolicCuspClass D) := finite_finiteCutCuspClasses Δ F z hz hf
  let : Finite I := inferInstanceAs (Finite (ConnectedComponents (boundary D C) ⊕ ParabolicCuspClass D))
  let E := actualTargetCompactHomeomorph Δ F z hz
  let E' := actualTargetCompactHomeomorph Λ F' z' hz'
  let hK := E.symm.trans (h.trans E')
  have hEnd (i : I) (p : actualTargetCompactSet Δ F z hz) :
      p.val ∈ (S).ends i ↔ (hK p).val ∈ (S').ends (e i) := by
    let q := E.symm p
    have hEq : E q = p := E.apply_symm_apply p
    have hFirst := actualTargetClosedEnd_attach_label Δ F hs hd z hz hf i q
    have hSecond := actualTargetClosedEnd_attach_label Λ F' hs' hd' z' hz' hf' (e i) (h q)
    rw [show (E q).val = p.val from congrArg Subtype.val hEq] at hFirst
    exact hFirst.trans ((hLabels i q).trans hSecond.symm)
  obtain ⟨G, hG⟩ := coreAndSelectedClosedCylinders_homeomorph_reindex S S' e U U' he
    (actualTargetCompactSet_isClosed Δ F z hz) (actualTargetCompactSet_isClosed Λ F' z' hz') hK hEnd
  let C₀ := native_closed_chamber_compact_and_cusps_homeomorph Δ F hs hd z hz
  let C₁ := native_closed_chamber_compact_and_cusps_homeomorph Λ F' hs' hd' z' hz'
  refine ⟨C₀.trans (G.trans C₁.symm), fun p => ?_⟩
  have heq : C₀ p.val = ⟨(E p).val, Or.inl (E p).property⟩ := Subtype.ext rfl
  change (G (C₀ p.val)).val = (h p).val.val
  rw [heq, hG]
  change (E' (h (E.symm (E p)))).val = _
  rw [E.symm_apply_apply]
  rfl

end TwoNativeChambers

end WP.V5.Local.MarkedReference
