import Papers.WP.Proof.Local.GenuineCutModuli.NativeCompletedChamberComparison
import Papers.WP.Proof.Local.GenuineCutModuli.NativeChamberAngularComparison

/-! A comparison of the whole actual closed native chamber can always
be extended over its exact original outward funnels. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 710000

open Set Function _root_.Topology
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Local.MarkedReference

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.Geometry.HyperbolicCusps PhysicalCuspLabels
open WP.Topology

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "D" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "X" => Space D C
local notation "K" => ConnectedComponents (boundary D C)
local notation "J" => markedIndex Δ F z
local notation "A" => actualTargetCompactSet Δ F z hz
local notation "S" => actualTargetClosedCylinderEnds Δ F hs hd z hz
local notation "L" => actualTargetEndCircle Δ F hs hd z hz
local notation "U" => range (Sum.inr : ParabolicCuspClass D → J)

private theorem native_funnel_meets_closed_chamber_at_compact_core
    (k : K) (x : OrbitSurface D) (hx : x ∈ (S).ends (.inl k)) :
    x ∈ imageDomain D C ↔ x ∈ A := by
  rw [native_closed_chamber_eq_compact_and_cusps Δ F hs hd z hz]
  exact ⟨fun h => h.elim id (fun hu => by
    obtain ⟨j,⟨c,rfl⟩,hc⟩ := mem_iUnion₂.mp hu
    exact (Set.disjoint_left.mp ((S).disjoint (show (Sum.inl k : J) ≠ Sum.inr c from Sum.inl_ne_inr)) hx hc).elim),
    Or.inl⟩

/-- The same exact complete native quotient separates as its original
closed chamber and the original outward physical cylinders. -/
def nativeChamberOutwardFunnelCylinders :
    ClosedCylinderEnds (imageDomain D C) (fun k : K => L (.inl k)) where
  ends k := (S).ends (.inl k)
  closed k := (S).closed (.inl k)
  disjoint _ _ h := (S).disjoint (fun he => h (Sum.inl.inj he))
  covers := by
    apply eq_univ_of_forall
    intro x
    have hx : x ∈ A ∪ (⋃ j, (S).ends j) := (S).covers.symm ▸ mem_univ x
    rcases hx with h | h
    · exact Or.inl h.1
    · obtain ⟨j,hj⟩ := mem_iUnion.mp h
      cases j with
      | inl k => exact Or.inr (mem_iUnion.mpr ⟨k,hj⟩)
      | inr c =>
        left
        rw [native_closed_chamber_eq_compact_and_cusps Δ F hs hd z hz]
        exact Or.inr (mem_iUnion₂.mpr ⟨Sum.inr c,⟨c,rfl⟩,hj⟩)
  chart k := (S).chart (.inl k)
  zero_iff k x :=
    (native_funnel_meets_closed_chamber_at_compact_core Δ F hs hd z hz k x.val x.property).trans
      ((S).zero_iff (.inl k) x)

variable (hf : OrbitSurface.area Δ univ ≠ ⊤)
local notation "M" => markedCoreBoundary Δ F hs hd z hz hf
local notation "T" => nativeChamberOutwardFunnelCylinders Δ F hs hd z hz
local notation "ell" => physicalPeriod Δ F hs hd z hz
local notation "χ" => (fun k : K => fun x : AddCircle (ell k) =>
  (physicalCircle Δ F hs hd z hz k x).val.val)

include hf in
/-- A funnel touches the original closed chamber exactly in its own
original physical cuff with the real primitive period. -/
theorem native_outward_funnel_attach_eq_physical_circle (k : K) :
    {p : X | p.val ∈ (T).ends k} = range (χ k) := by
  let E := actualTargetCompactHomeomorph Δ F z hz
  let B := markedCircleHomeomorph Δ F hs hd z hz hf
  ext x
  constructor
  · intro hx
    have hxS : x.val ∈ (S).ends (.inl k) := hx
    have hxA := (native_funnel_meets_closed_chamber_at_compact_core Δ F hs hd z hz k x.val hxS).mp x.property
    let q : finiteCutCompactCore Δ F z hz := E.symm ⟨x.val,hxA⟩
    have hQ : E q = ⟨x.val,hxA⟩ := E.apply_symm_apply _
    have hqx : q.val = x := by
      apply Subtype.ext
      exact congrArg (fun p : A => p.val) hQ
    have hq : (E q).val ∈ (S).ends (.inl k) := by rwa [hQ]
    obtain ⟨hb,hLabel⟩ := (actualTargetClosedEnd_attach_label Δ F hs hd z hz hf (.inl k) q).mp hq
    obtain ⟨⟨j,t⟩,ht⟩ := B.surjective (⟨q,hb⟩ : M)
    have he := markedBoundaryComponents_mk Δ F hs hd z hz hf j t
    rw [ht,hLabel] at he
    subst j
    refine ⟨t,?_⟩
    change ((B ⟨.inl k,t⟩).val).val = x
    exact (congrArg (fun q : M => q.val.val) ht).trans hqx
  · rintro ⟨t,rfl⟩
    let q := (B ⟨Sum.inl k,t⟩).val
    change (E q).val ∈ (S).ends (.inl k)
    apply (actualTargetClosedEnd_attach_label Δ F hs hd z hz hf (.inl k) q).mpr
    exact ⟨(B ⟨Sum.inl k,t⟩).property,markedBoundaryComponents_mk Δ F hs hd z hz hf (.inl k) t⟩

variable (Λ : Subgroup SL(2, ℝ)) [DiscreteTopology Λ] [IsCancelSMul Λ ℍ]
  (F' : Finset (Classes.Primitive Λ))
  (hs' : ∀ c ∈ F', InjOn (OrbitSurface.projection Λ ∘ (Classes.representative Λ c).axis)
    (Ico 0 (Classes.length Λ c)))
  (hd' : ∀ c ∈ F', ∀ d ∈ F', c ≠ d → Disjoint (Classes.trace Λ c) (Classes.trace Λ d))
  (z' : ℍ) (hz' : z' ∈ cutOpen Λ F') (hf' : OrbitSurface.area Λ univ ≠ ⊤)

local notation "D'" => pieceGroup Λ F' z'
local notation "C'" => pieceDomain Λ F' z'
local notation "X'" => Space D' C'
local notation "K'" => ConnectedComponents (boundary D' C')
local notation "T'" => nativeChamberOutwardFunnelCylinders Λ F' hs' hd' z' hz'
local notation "ell'" => physicalPeriod Λ F' hs' hd' z' hz'
local notation "χ'" => (fun k : K' => fun x : AddCircle (ell' k) =>
  (physicalCircle Λ F' hs' hd' z' hz' k x).val.val)

include hf hf' in
/-- Any true closed piece comparison that preserves each specified
physical cuff circle extends over the actual full complete quotients,
retaining the comparison pointwise on the whole original closed piece. -/
theorem native_completed_chambers_homeomorph_of_closed_cuffs
    (β : K ≃ K') (f : X ≃ₜ X') (hMatch : ∀ k, f '' range (χ k) = range (χ' (β k))) :
    ∃ H : OrbitSurface D ≃ₜ OrbitSurface D',
      (∀ p : X, H p.val = (f p).val) ∧
      (∀ i : K, H '' (T).ends i = (T').ends (β i)) ∧
      H '' imageDomain D C = imageDomain D' C' := by
  let : Finite K := finite_cut_boundary_components Δ F hs hd z hz
  have hC (k : K) (x : X) : x.val ∈ (T).ends k ↔ (f x).val ∈ ((T').reindex β).ends k := by
    change x ∈ {p : X | p.val ∈ (T).ends k} ↔
      f x ∈ {p : X' | p.val ∈ (T').ends (β k)}
    rw [native_outward_funnel_attach_eq_physical_circle Δ F hs hd z hz hf,
      native_outward_funnel_attach_eq_physical_circle Λ F' hs' hd' z' hz' hf',
      ← hMatch,f.injective.mem_set_image]
  obtain ⟨θ,H,hCore,hEnds⟩ := coreAndClosedCylinders_homeomorph_matching_attach T ((T').reindex β)
    (imageDomain_closed D C (pieceDomain_invariant Δ F z) (pieceDomain_closed Δ F z))
    (imageDomain_closed D' C' (pieceDomain_invariant Λ F' z') (pieceDomain_closed Λ F' z')) f hC
  refine ⟨H,hCore,fun k => ?_,?_⟩
  · apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      rw [hEnds k ⟨x,hx⟩]
      exact (((T).extendAngle ((T').reindex β) θ k) ⟨x,hx⟩).property
    · intro x hx
      obtain ⟨y,hy⟩ := ((T).extendAngle ((T').reindex β) θ k).surjective ⟨x,hx⟩
      exact ⟨y.val,y.property,(hEnds k y).trans (congrArg Subtype.val hy)⟩
  · apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      rw [hCore ⟨x,hx⟩]
      exact (f ⟨x,hx⟩).property
    · intro x hx
      obtain ⟨y,hy⟩ := f.surjective ⟨x,hx⟩
      exact ⟨y.val,y.property,(hCore y).trans (congrArg Subtype.val hy)⟩

end WP.V5.Local.MarkedReference
