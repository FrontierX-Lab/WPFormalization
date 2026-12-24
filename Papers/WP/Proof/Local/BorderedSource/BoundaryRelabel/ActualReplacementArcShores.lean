import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualSingleCuffGeodesicCrossings
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ReplacementArcSides

/-! Both real replacement geodesic arcs lie on their two literal closed
shores of the original open coarse chamber. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

open Set Function _root_.Topology
open scoped UpperHalfPlane MatrixGroups Topology unitInterval

namespace WP.V5.BoundaryRelabelProposal

open WP.External.PantsCluster WP.External.HyperbolicPacking WP.External.ShortLoopStraighteningGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain FreeLoops
open FiniteCut.MarkedCut FiniteCut.GlobalFactory FiniteCut.RegionCompletion
open FiniteCut.OriginalBD FiniteCut.PhysicalCuspLabels WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.IntersectionCandidate
open WP.V5.Local.ConformalWitness.ActualCrossing (crossAt_preimage_openEmbedding)
open WP.V5.Local.ConformalWitness.RootedGeodesics (primitive_axis_mem_trace primitive_axis_periodic
  primitive_axis_injOn periodic_eq_iff)

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
local notation "π" => OrbitSurface.projection Δ

private theorem primitive_axis_injOn_shifted_period
    (u : PrimitiveAxis (DeckGroup Δ) univ) (hu : (primitiveLoop Δ u).Simple) (s : ℝ) :
    InjOn (π ∘ u.axis) (Ico s (s+u.period)) := by
  intro x hx y hy he
  obtain ⟨j,hj⟩ := (periodic_eq_iff u.period_pos (primitive_axis_periodic Δ u)
    (primitive_axis_injOn Δ u hu) x y).mp he
  have hL : (-1 : ℝ) < (j : ℝ) := by
    apply (mul_lt_mul_iff_right₀ u.period_pos).mp
    linarith only [hx.1,hx.2,hy.1,hy.2,hj]
  have hR : (j : ℝ) < 1 := by
    apply (mul_lt_mul_iff_right₀ u.period_pos).mp
    linarith only [hx.1,hx.2,hy.1,hy.2,hj]
  have hj₀ : j = 0 := by
    have hL' : -1 < j := by exact_mod_cast hL
    have hR' : j < 1 := by exact_mod_cast hR
    omega
  simpa only [hj₀,Int.cast_zero,zero_mul,add_zero] using hj.symm

private theorem closure_preimage_of_subset {Z : Type} [TopologicalSpace Z]
    (U W : Set Z) (hUW : U ⊆ W) :
    closure (Subtype.val ⁻¹' U : Set W) = Subtype.val ⁻¹' closure U := by
  rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
  congr 2
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact hy
  · intro hx
    exact ⟨⟨x,hUW hx⟩,hx,rfl⟩

variable {n r k : ℕ} (κ : Fin r → Classes.Primitive Δ) (hi : Injective κ)
variable (hs : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ i)).axis)
  (Ico 0 (Classes.length Δ (κ i))))
variable (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
variable (hf : OrbitSurface.area Δ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Δ) (ι : Fin k ↪ Fin r)

local notation "F" => orderedCut Δ κ
local notation "D" => cutData Δ κ hi hs hd hf β
local notation "K" => orderedCut Δ (κ ∘ ι)
local notation "α" => componentEquiv Δ κ hi hs hd hf β
local notation "η" => componentEquiv Δ (κ ∘ ι) (hi.comp ι.injective) (fun i => hs (ι i))
  (fun i j h => hd (ι i) (ι j) (ι.injective.ne h)) hf β
local notation "parent" => nativeOrderedParentLabel Δ κ hi hs hd hf β ι
local notation "vAt" j:max => (D).edgeVertex j
local notation "W" e:max => componentImage Δ K ((η).symm (parent (vAt (e,0))))
local notation "Ω" j:max => ambientComponentImage Δ F (lift Δ F (sideVertex Δ κ hi hs hd j))
local notation "cuffLoop" e:max => Classes.trace Δ (κ e)

/-- The two geodesic subarcs between the original intersection points
are carried by different retained closures of the two old pants. -/
theorem actual_ordered_replacement_axis_opposite_shores
    (e : Fin r) (hOmit : ∀ j : Fin r, j ∉ range ι ↔ j = e)
    (hNe : (vAt (e,0)) ≠ (vAt (e,1)))
    (a : PrimitiveAxis (DeckGroup Δ) univ) (hSimple : (primitiveLoop Δ a).Simple)
    (hInside : (primitiveLoop Δ a).trace ⊆ W e)
    (s t : ℝ) (hst : s < t) (htP : t < s+a.period)
    (hTwo : (primitiveLoop Δ a).trace ∩ cuffLoop e = {π (a.axis s),π (a.axis t)})
    (hCross : CrossAt (cuffLoop e) (primitiveLoop Δ a).trace (π (a.axis s))) :
    ((π ∘ a.axis) '' Icc s t ⊆ closure (Ω (e,0)) ∧
      (π ∘ a.axis) '' Icc t (s+a.period) ⊆ closure (Ω (e,1))) ∨
    ((π ∘ a.axis) '' Icc s t ⊆ closure (Ω (e,1)) ∧
      (π ∘ a.axis) '' Icc t (s+a.period) ⊆ closure (Ω (e,0))) := by
  classical
  let Z := W e
  let V₀ := Ω (e,0)
  let V₁ := Ω (e,1)
  let E := cuffLoop e
  have hWhole : Z = V₀ ∪ V₁ ∪ E := by
    have h := native_ordered_single_cuff_chamber_decomposition Δ κ hi hs hd hf β ι e hOmit
    change Z = componentImage Δ F ((α).symm (α (sideVertex Δ κ hi hs hd (e,0)))) ∪
      componentImage Δ F ((α).symm (α (sideVertex Δ κ hi hs hd (e,1)))) ∪ E at h
    simpa only [Equiv.symm_apply_apply,componentImage] using h
  have hAvoid (b : Fin 2) : Disjoint (Ω (e,b)) E := by
    apply disjoint_left.mpr
    intro x hx hE
    have h := ambient_image_subset Δ F (lift Δ F (sideVertex Δ κ hi hs hd (e,b))) hx
    exact h ⟨κ e,Finset.mem_image.mpr ⟨e,Finset.mem_univ _,rfl⟩,hE⟩
  have hApart : Disjoint V₀ V₁ :=
    componentImages_disjoint Δ F (fun h => hNe (congrArg α h))
  let C : Set Z := Subtype.val ⁻¹' E
  let U : Set Z := Subtype.val ⁻¹' V₀
  let V : Set Z := Subtype.val ⁻¹' V₁
  have hSide : Cᶜ = U ∪ V := by
    ext x
    change x.val ∉ E ↔ x.val ∈ V₀ ∨ x.val ∈ V₁
    constructor
    · intro h
      exact ((hWhole ▸ x.property : x.val ∈ (V₀ ∪ V₁) ∪ E).resolve_right h)
    · rintro (h | h)
      · exact fun he => Set.disjoint_left.mp (hAvoid 0) h he
      · exact fun he => Set.disjoint_left.mp (hAvoid 1) h he
  have hZU : V₀ ⊆ Z := hWhole.symm ▸ subset_union_left.trans subset_union_left
  have hZV : V₁ ⊆ Z := hWhole.symm ▸ subset_union_right.trans subset_union_left
  have hW : IsOpen Z := componentImage_open Δ K _
  let A : ℝ → Z := fun x => ⟨π (a.axis x),hInside (primitive_axis_mem_trace Δ a x)⟩
  have hA : Continuous A := ((OrbitSurface.continuous_projection Δ).comp a.isometry.continuous).subtype_mk _
  have hAInj : InjOn A (Ico s (s+a.period)) :=
    fun _ hx _ hy h => primitive_axis_injOn_shifted_period Δ a hSimple s hx hy (congrArg Subtype.val h)
  have hPer : Periodic A a.period :=
    fun x => Subtype.ext (primitive_axis_periodic Δ a x)
  have hRange : range A = (Subtype.val ⁻¹' (primitiveLoop Δ a).trace : Set Z) := by
    ext x
    constructor
    · rintro ⟨t,rfl⟩
      exact primitive_axis_mem_trace Δ a t
    · rintro ⟨j,hj⟩
      exact ⟨(j : ℝ)*a.period,Subtype.ext hj⟩
  have hTwo' : range A ∩ C = {A s,A t} := by
    rw [hRange,← preimage_inter,hTwo]
    ext x
    constructor
    · rintro (h | h)
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext h)
    · rintro (h | h)
      · exact Or.inl (congrArg Subtype.val h)
      · exact Or.inr (congrArg Subtype.val h)
  have hCross' : CrossAt C (range A) (A s) := by
    rw [hRange]
    exact crossAt_preimage_openEmbedding _ hW.isOpenEmbedding_subtypeVal
      E (primitiveLoop Δ a).trace (A s) hCross
  have hsE : (A s).val ∈ E := ((hTwo.symm ▸ Or.inl rfl) :
    π (a.axis s) ∈ (primitiveLoop Δ a).trace ∩ E).2
  have hUC : A s ∈ closure U := by
    rw [closure_preimage_of_subset V₀ Z hZU]
    exact frontier_subset_closure (trace_subset_frontier_side_vertex Δ κ hi hs hd (e,0) hsE)
  have hVC : A s ∈ closure V := by
    rw [closure_preimage_of_subset V₁ Z hZV]
    exact frontier_subset_closure (trace_subset_frontier_side_vertex Δ κ hi hs hd (e,1) hsE)
  have hOpenU : IsOpen U := (componentImage_open Δ F _).preimage continuous_subtype_val
  have hOpenV : IsOpen V := (componentImage_open Δ F _).preimage continuous_subtype_val
  have hD : Disjoint U V := hApart.preimage Subtype.val
  have hCut := replacement_two_arcs_lie_on_opposite_closed_sides A hA a.period_pos hPer hst htP
    hAInj C U V hOpenU hOpenV hD hSide hUC hVC hCross' hTwo'
  have hLift {T : Set ℝ} {S : Set (OrbitSurface Δ)} (hSZ : S ⊆ Z)
      (hC : A '' T ⊆ closure (Subtype.val ⁻¹' S : Set Z)) :
      (π ∘ a.axis) '' T ⊆ closure S := by
    rw [closure_preimage_of_subset S Z hSZ] at hC
    rintro _ ⟨x,hx,rfl⟩
    exact hC ⟨x,hx,rfl⟩
  rcases hCut with h | h
  · exact Or.inl ⟨hLift hZU h.1,hLift hZV h.2⟩
  · exact Or.inr ⟨hLift hZV h.1,hLift hZU h.2⟩

#print axioms actual_ordered_replacement_axis_opposite_shores

end WP.V5.BoundaryRelabelProposal
