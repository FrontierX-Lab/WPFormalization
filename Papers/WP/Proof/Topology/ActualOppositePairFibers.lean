import Papers.WP.Proof.Topology.ActualOppositeSideCircles

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology Pointwise
open Set Metric _root_.Topology Relation

namespace WP.Geometry.HyperbolicModel.FiniteCut.OppositeRegluing

open PrimitiveAxisBridge ConvexDomain GlobalFactory IntrinsicBoundary RegionCompletion
open MarkedCut
open WP.External WP.External.ShortFillingGeometry WP.Geometry.HyperbolicCusps

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable {k n : ℕ} (κ : Fin k → Classes.Primitive Δ) (hi : Function.Injective κ)
variable (hs : ∀ e, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ e)).axis)
  (Ico 0 (Classes.length Δ (κ e))))
variable (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
variable (hf : OrbitSurface.area Δ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Δ)
local notation "F" => orderedCut Δ κ
local notation "hS" => orderedCut_simple Δ κ hs
local notation "hD" => orderedCut_disjoint Δ κ hd
local notation "α" => componentIndex Δ F hf hS hD
local notation "D" => cutData Δ κ hi hs hd hf β
local notation "v" a:max => Equiv.symm α a
local notation "z" a:max => GlobalFactory.lift Δ F (Equiv.symm α a)
local notation "Γ" a:max => groupAt Δ F (Equiv.symm α a)
local notation "C" a:max => pieceDomain Δ F (GlobalFactory.lift Δ F (Equiv.symm α a))
local notation "B" a:max => bordered Δ F hf hS hD (Equiv.symm α a)
local notation "P" a:max => pieceAt Δ κ hi hs hd hf β a
local notation "a" e:max j:max => sideIndex Δ κ hi hs hd hf β e j

/-- Only literal opposite boundary points with the same original circle parameter generate. -/
def PairStep (x y : Pieces Δ κ hi hs hd hf β) : Prop :=
  ∃ e : Fin k, ∃ t : AddCircle (Classes.length Δ (κ e)),
    x = side Δ κ hi hs hd hf β e 0 t ∧ y = side Δ κ hi hs hd hf β e 1 t

def pairingSetoid : Setoid (Pieces Δ κ hi hs hd hf β) :=
  EqvGen.setoid (PairStep Δ κ hi hs hd hf β)

/-- Every actual physical boundary point is on its actual ordered side circle. -/
theorem boundary_point_side (b : Fin (D).components) (q : (B b).surface.Point)
    (hb : q ∈ boundary (Γ b) (C b)) :
    ∃ e : Fin k, ∃ j : Fin 2, ∃ t : AddCircle (Classes.length Δ (κ e)),
      (⟨b, q⟩ : Pieces Δ κ hi hs hd hf β) = side Δ κ hi hs hd hf β e j t := by
  have hqB : q ∈ intrinsicBoundary (B b) :=
    (intrinsicBoundary_eq Δ F (z b) (lift_mem Δ F _) hf hS hD).symm ▸ hb
  change q ∈ intrinsicBoundary
    (OriginalBD.borderedGeometry Δ F (z b) (lift_mem Δ F _) hf hS hD) at hqB
  rw [← physicalCurve_cover Δ F (z b) (lift_mem Δ F _) hf hS hD] at hqB
  obtain ⟨i, hqi⟩ := mem_iUnion.mp hqB
  rcases hlabel : (halfSideEquiv Δ κ hi hs hd hf β b i).val with ⟨e, j⟩
  have heq : a e j = b := by
    have h := (halfSideEquiv Δ κ hi hs hd hf β b i).property
    rw [hlabel] at h
    exact h
  subst b
  have hindex : sideBoundaryIndex Δ κ hi hs hd hf β e j = i := by
    apply (halfSideEquiv Δ κ hi hs hd hf β (a e j)).injective
    rw [sideBoundaryIndex, Equiv.apply_symm_apply]
    exact Subtype.ext hlabel.symm
  have hcc : ConnectedComponents.mk (⟨q, hb⟩ : boundary (Γ(a e j)) (C (a e j))) =
      physicalIndex Δ F (z (a e j)) (lift_mem Δ F _) hf hS hD i := by
    have h := physicalCurve_trace_component Δ F (z (a e j)) (lift_mem Δ F _) hf hS hD i
    have hmem : (⟨q, hb⟩ : boundary (Γ(a e j)) (C (a e j))) ∈
        {p : boundary (Γ(a e j)) (C (a e j)) |
          p.val ∈ (OriginalBD.borderedGeometry Δ F (z (a e j)) (lift_mem Δ F _) hf hS
            hD).curves.trace (physicalCurve Δ F (z (a e j))
            (lift_mem Δ F _) hf hS hD i)} := hqi
    rwa [h] at hmem
  rw [← hindex] at hcc
  obtain ⟨t, ht⟩ := sidePoint_surjective_component Δ κ hi hs hd hf β e j ⟨q, hb⟩ hcc
  refine ⟨e, j, t, ?_⟩
  change (⟨a e j, q⟩ : Pieces Δ κ hi hs hd hf β) = ⟨a e j, sidePoint Δ κ hi hs hd hf β e j t⟩
  rw [ht]

theorem point_interior_or_side (q : Pieces Δ κ hi hs hd hf β) :
    q.2 ∈ intrinsicInterior (B q.1) ∨
      ∃ e : Fin k, ∃ j : Fin 2, ∃ t : AddCircle (Classes.length Δ (κ e)),
        q = side Δ κ hi hs hd hf β e j t := by
  rcases q with ⟨b, q⟩
  obtain ⟨x, rfl⟩ := restrictedProjection_surjective (Γ b) (C b) q
  by_cases hx : x.val ∈ cutComponent Δ F (z b)
  · left
    exact (mem_intrinsicInterior Δ F (z b) (lift_mem Δ F _) hf hS hD _).mpr ⟨x, hx, rfl⟩
  · have hxF : x.val ∈ frontier (C b) := (mem_frontier_iff_notMem_interior x.property).mpr (by
      rwa [pieceDomain_interior_eq_component Δ F (z b) (lift_mem Δ F _)])
    have hb : restrictedProjection (Γ b) (C b) x ∈ boundary (Γ b) (C b) := by
      change x.val ∈ OrbitSurface.projection (Γ b) ⁻¹' frontier (imageDomain (Γ b) (C b))
      rwa [preimage_frontier _ _ (pieceDomain_invariant Δ F (z b))]
    exact Or.inr (boundary_point_side Δ κ hi hs hd hf β b _ hb)

theorem interior_ambient_component (q : Pieces Δ κ hi hs hd hf β)
    (hq : q.2 ∈ intrinsicInterior (B q.1)) :
    ambientPoint Δ κ hi hs hd hf β q ∈ componentImage Δ F (v q.1) := by
  exact (ambient_image_interior Δ F (z q.1) (lift_mem Δ F _) hf hS hD).subset ⟨q.2, hq, rfl⟩

theorem interior_ambient_not_cut (q : Pieces Δ κ hi hs hd hf β)
    (hq : q.2 ∈ intrinsicInterior (B q.1)) :
    ambientPoint Δ κ hi hs hd hf β q ∉ cutTrace Δ F :=
  ambient_image_subset Δ F _ (interior_ambient_component Δ κ hi hs hd hf β q hq)

theorem side_ambient_trace (e : Fin k) (j : Fin 2) (t : AddCircle (Classes.length Δ (κ e))) :
    ambientPoint Δ κ hi hs hd hf β (side Δ κ hi hs hd hf β e j t) ∈ Classes.trace Δ (κ e) := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective t
  rw [side_ambient_real]
  exact ⟨_, mem_range_self r, rfl⟩

theorem side_ambient_cut (e : Fin k) (j : Fin 2) (t : AddCircle (Classes.length Δ (κ e))) :
    ambientPoint Δ κ hi hs hd hf β (side Δ κ hi hs hd hf β e j t) ∈ cutTrace Δ F :=
  ⟨κ e, (orderedCutEquiv Δ κ hi e).property, side_ambient_trace Δ κ hi hs hd hf β e j t⟩

theorem interior_fiber_eq (x y : Pieces Δ κ hi hs hd hf β)
    (hx : x.2 ∈ intrinsicInterior (B x.1)) (hy : y.2 ∈ intrinsicInterior (B y.1))
    (he : ambientPoint Δ κ hi hs hd hf β x = ambientPoint Δ κ hi hs hd hf β y) : x = y := by
  rcases x with ⟨b, q⟩
  rcases y with ⟨c, r⟩
  have hq := interior_ambient_component Δ κ hi hs hd hf β ⟨b, q⟩ hx
  have hr := interior_ambient_component Δ κ hi hs hd hf β ⟨c, r⟩ hy
  have hp := ambient_image_subset Δ F _ hq
  have hcommon : ambientPoint Δ κ hi hs hd hf β ⟨b, q⟩ ∈ componentImage Δ F (v c) := by
    rw [he]
    exact hr
  have hv := ((componentImage_iff Δ F (v b) ⟨_, hp⟩).mp hq).symm.trans
    ((componentImage_iff Δ F (v c) ⟨_, hp⟩).mp hcommon)
  have hbc := (α).symm.injective hv
  subst c
  change (P b).point q = (P b).point r at he
  have hqr := (P b).interior_injective hx hy he
  change q = r at hqr
  exact congrArg (fun u : (P b).model.surface.Point => (⟨b, u⟩ : Pieces Δ κ hi hs hd hf β)) hqr

theorem side_ambient_independent (e : Fin k) (j l : Fin 2)
    (t : AddCircle (Classes.length Δ (κ e))) :
    ambientPoint Δ κ hi hs hd hf β (side Δ κ hi hs hd hf β e j t) =
      ambientPoint Δ κ hi hs hd hf β (side Δ κ hi hs hd hf β e l t) := by
  fin_cases j <;> fin_cases l
  · rfl
  · exact side_ambient_equal Δ κ hi hs hd hf β e t
  · exact (side_ambient_equal Δ κ hi hs hd hf β e t).symm
  · rfl

theorem pairStep_same_ambient (x y : Pieces Δ κ hi hs hd hf β)
    (h : PairStep Δ κ hi hs hd hf β x y) :
    ambientPoint Δ κ hi hs hd hf β x = ambientPoint Δ κ hi hs hd hf β y := by
  obtain ⟨e, t, rfl, rfl⟩ := h
  exact side_ambient_equal Δ κ hi hs hd hf β e t

theorem eqvGen_same_ambient (x y : Pieces Δ κ hi hs hd hf β)
    (h : EqvGen (PairStep Δ κ hi hs hd hf β) x y) :
    ambientPoint Δ κ hi hs hd hf β x = ambientPoint Δ κ hi hs hd hf β y := by
  induction h with
  | rel u w huw => exact pairStep_same_ambient Δ κ hi hs hd hf β u w huw
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ hab hbc => exact hab.trans hbc

/-- The converse is the actual whole fiber classification, not a kernel-based definition. -/
theorem same_ambient_eqvGen (x y : Pieces Δ κ hi hs hd hf β)
    (he : ambientPoint Δ κ hi hs hd hf β x = ambientPoint Δ κ hi hs hd hf β y) :
    EqvGen (PairStep Δ κ hi hs hd hf β) x y := by
  rcases point_interior_or_side Δ κ hi hs hd hf β x with hx | ⟨e, j, s, rfl⟩
  · rcases point_interior_or_side Δ κ hi hs hd hf β y with hy | ⟨e, j, t, rfl⟩
    · have hxy := interior_fiber_eq Δ κ hi hs hd hf β x y hx hy he
      subst y
      exact EqvGen.refl _
    · exact (interior_ambient_not_cut Δ κ hi hs hd hf β x hx
        (he.symm ▸ side_ambient_cut Δ κ hi hs hd hf β e j t)).elim
  · rcases point_interior_or_side Δ κ hi hs hd hf β y with hy | ⟨f, l, t, rfl⟩
    · exact (interior_ambient_not_cut Δ κ hi hs hd hf β y hy
        (he ▸ side_ambient_cut Δ κ hi hs hd hf β e j s)).elim
    · have hef : e = f := by
        by_contra hne
        exact Set.disjoint_left.mp (hd e f hne)
          (side_ambient_trace Δ κ hi hs hd hf β e j s)
          (he.symm ▸ side_ambient_trace Δ κ hi hs hd hf β f l t)
      subst f
      have hst : s = t := side_ambient_injective Δ κ hi hs hd hf β e j
        (he.trans (side_ambient_independent Δ κ hi hs hd hf β e l j t))
      subst t
      fin_cases j <;> fin_cases l
      · exact EqvGen.refl _
      · exact EqvGen.rel _ _ ⟨e, s, rfl, rfl⟩
      · exact EqvGen.symm _ _ (EqvGen.rel _ _ ⟨e, s, rfl, rfl⟩)
      · exact EqvGen.refl _

theorem ambient_fiber_iff (x y : Pieces Δ κ hi hs hd hf β) :
    ambientPoint Δ κ hi hs hd hf β x = ambientPoint Δ κ hi hs hd hf β y ↔
      EqvGen (PairStep Δ κ hi hs hd hf β) x y :=
  ⟨same_ambient_eqvGen Δ κ hi hs hd hf β x y, eqvGen_same_ambient Δ κ hi hs hd hf β x y⟩

end WP.Geometry.HyperbolicModel.FiniteCut.OppositeRegluing
