import Papers.WP.Proof.Local.MarkedReference.ActualTargetAttachingLabels
import Papers.WP.Proof.Local.MarkedReference.ActualReferenceAttachingLabels
import Papers.WP.Proof.Local.MarkedReference.ActualSameGenusQuotients

/-! The compact pair models extend to the two literal complete quotients
with an actual end bijection and the corresponding original cylinders. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Local.MarkedReference

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.CoreMarking
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicCusps WP.Topology PrimitiveAxisBridge FiniteCut PhysicalCuspLabels
open WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.V5.Spectral.ActualCuspCountProof

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ))
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
variable (z : ℍ) (hz : z ∈ cutOpen Δ F) (hf : OrbitSurface.area Δ univ ≠ ⊤)
variable (G : Subgroup SL(2, ℝ)) [DiscreteTopology G] [IsCancelSMul G ℍ]
variable (hG : OrbitSurface.area G univ ≠ ⊤)
variable (d : ℝ) (hd0 : 0 < d) (hd1 : d < 1 / 4)

local notation "D" => pieceGroup Δ F z
local notation "Kref" => deepParabolicTruncation G d
local notation "Bref" => coreBoundary G d
local notation "S" => actualClosedCuspCylinders G d hd0 hd1
local notation "Ktgt" => finiteCutCompactCore Δ F z hz
local notation "Btgt" => markedCoreBoundary Δ F hs hd z hz hf
local notation "T" => actualTargetClosedCylinderEnds Δ F hs hd z hz
local notation "A" => actualTargetEndCircle Δ F hs hd z hz
local notation "J" => markedIndex Δ F z

include hG in
/-- Attach both complete ends along the same exact compact pair map. The
actual end bijection is induced from the original compact boundaries. -/
theorem actual_matching_core_pairs_extend {g n : ℕ}
    (P : StandardOrientable.PairModel Kref Bref g n)
    (Q : StandardOrientable.PairModel Ktgt Btgt g n) :
    ∃ (ε : ParabolicCuspClass G ≃ J)
      (θ : ∀ c, AddCircle (cuspClassShift G c) ≃ₜ A (ε c))
      (H : OrbitSurface G ≃ₜ OrbitSurface D),
      (∀ p : Kref, H p = (actualTargetCompactHomeomorph Δ F z hz
          ((P.homeomorph.trans Q.homeomorph.symm) p)).val) ∧
      (∀ c (p : (S).ends c), H p = ((S).extendAngle ((T).reindex ε) θ c p).val) := by
  let h := P.homeomorph.trans Q.homeomorph.symm
  have hB (p : Kref) : p ∈ Bref ↔ h p ∈ Btgt := by
    rw [P.mem_boundary_iff,Q.mem_boundary_iff]
    change P.homeomorph p ∈ StandardOrientable.boundary g n ↔
      Q.homeomorph (Q.homeomorph.symm (P.homeomorph p)) ∈ StandardOrientable.boundary g n
    rw [Q.homeomorph.apply_symm_apply]
  let hb := h.subtype hB
  let sr := actualReferenceAttachingLabels G hG d hd0 hd1
  let tr := markedBoundaryComponents Δ F hs hd z hz hf
  let ec := StandardOrientable.componentsEquiv hb
  let ε := sr.symm.trans (ec.trans tr)
  have hLabel (p : Bref) :
      ε (sr (ConnectedComponents.mk p)) = tr (ConnectedComponents.mk (hb p)) := by
    change tr (ec (sr.symm (sr (ConnectedComponents.mk p)))) = _
    rw [sr.symm_apply_apply]
    rfl
  let k := h.trans (actualTargetCompactHomeomorph Δ F z hz)
  have hMatch (c : ParabolicCuspClass G) (p : Kref) :
      p.val ∈ (S).ends c ↔ (k p).val ∈ ((T).reindex ε).ends c := by
    change p.val ∈ (S).ends c ↔
      (actualTargetCompactHomeomorph Δ F z hz (h p)).val ∈
        actualTargetClosedEndSets Δ F hs hd z hz (ε c)
    rw [actualReferenceClosedEnd_attach_label G hG d hd0 hd1,
      actualTargetClosedEnd_attach_label Δ F hs hd z hz hf]
    constructor
    · rintro ⟨hbp,hc⟩
      refine ⟨(hB p).mp hbp,?_⟩
      exact (hLabel ⟨p,hbp⟩).symm.trans (congrArg ε hc)
    · rintro ⟨hbp,hc⟩
      refine ⟨(hB p).mpr hbp,ε.injective ?_⟩
      exact (hLabel ⟨p,(hB p).mpr hbp⟩).trans hc
  let := finite_parabolicCuspClass G hG
  obtain ⟨θ,H,hH,hEnds⟩ :=
    coreAndClosedCylinders_homeomorph_matching_attach S ((T).reindex ε)
      (WP.Geometry.HyperbolicCompactCore.isOpen_parabolicThinPart G d).isClosed_compl
      (actualTargetCompactSet_isClosed Δ F z hz) k hMatch
  exact ⟨ε,θ,H,hH,hEnds⟩

end WP.V5.Local.MarkedReference
