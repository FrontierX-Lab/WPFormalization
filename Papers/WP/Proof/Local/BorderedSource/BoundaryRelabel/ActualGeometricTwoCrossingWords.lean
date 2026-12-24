import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.NativeGeometricFourEndedSwap
import Papers.WP.Proof.Local.ConformalWitness.IntersectionCandidate.StraightenedLiftCrossing

/-! Read the shared period words of a four-ended change directly from the
two intersections of the specified actual geodesics. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

open Set Function _root_.Topology
open scoped UpperHalfPlane MatrixGroups Pointwise Topology

namespace WP.V5.BoundaryRelabelProposal

open WP.External.HyperbolicPacking WP.External.ShortLoopStraighteningGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain FreeLoops
open FiniteCut.MarkedCut FiniteCut.GlobalFactory FiniteCut.RegionCompletion
open WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.IntersectionCandidate

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable {n r k : ℕ} (κ κ' : Fin r → Classes.Primitive Δ)
variable (hi : Injective κ) (hI : Injective κ')
variable (hs : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ i)).axis)
  (Ico 0 (Classes.length Δ (κ i))))
variable (hS : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ' i)).axis)
  (Ico 0 (Classes.length Δ (κ' i))))
variable (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
variable (hD : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ' i)) (Classes.trace Δ (κ' j)))
variable (hf : OrbitSurface.area Δ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Δ) (ι : Fin k ↪ Fin r)

local notation "F" => orderedCut Δ κ
local notation "K" => orderedCut Δ (κ ∘ ι)
local notation "D" => cutData Δ κ hi hs hd hf β
local notation "η" => componentEquiv Δ (κ ∘ ι) (hi.comp ι.injective) (fun i => hs (ι i))
  (fun i j h => hd (ι i) (ι j) (ι.injective.ne h)) hf β
local notation "parent" => nativeOrderedParentLabel Δ κ hi hs hd hf β ι
local notation "W" e:max => componentImage Δ K ((η).symm (parent ((D).edgeVertex (e,0))))
local notation "π" => OrbitSurface.projection Δ

include hD in
/-- The specified replacement stays in the old omitted original chamber:
its complete geodesic is connected, misses every spectator, and meets the
omitted old geodesic on this same quotient. -/
theorem actual_geometric_replacement_trace_in_omitted_chamber
    (e : Fin r) (hOmit : ∀ j : Fin r, j ∉ range ι ↔ j = e)
    (hKeep : κ' ∘ ι = κ ∘ ι)
    (hMeet : (Classes.trace Δ (κ' e) ∩ Classes.trace Δ (κ e)).Nonempty) :
    Classes.trace Δ (κ' e) ⊆ W e := by
  classical
  let c := (η).symm (parent ((D).edgeVertex (e,0)))
  have hOld : Classes.trace Δ (κ e) ⊆ W e := by
    rw [native_ordered_single_cuff_chamber_decomposition Δ κ hi hs hd hf β ι e hOmit]
    exact subset_union_right
  have hNoCut : Classes.trace Δ (κ' e) ⊆ complement Δ K := by
    intro x hx he
    obtain ⟨u, hu, hX⟩ := he
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
    have he' : e ≠ ι j := fun h => (hOmit (ι j)).mpr h.symm (mem_range_self j)
    have hEq : κ' (ι j) = κ (ι j) := congrFun hKeep j
    have hXt : x ∈ Classes.trace Δ (κ' (ι j)) := by
      rw [hEq]
      exact hX
    exact disjoint_left.mp (hD e (ι j) he') hx hXt
  obtain ⟨x, hxNew, hxOld⟩ := hMeet
  let X := (Subtype.val : complement Δ K → OrbitSurface Δ) ⁻¹' Classes.trace Δ (κ' e)
  have hXPre : IsPreconnected X := by
    apply IsInducing.subtypeVal.isPreconnected_image.mp
    rw [Subtype.image_preimage_coe, inter_eq_right.mpr hNoCut, Classes.trace]
    exact (isPreconnected_range (Classes.representative Δ (κ' e)).isometry.continuous).image _
      (OrbitSurface.continuous_projection Δ).continuousOn
  intro p hp
  let x₀ : complement Δ K := ⟨x, hNoCut hxNew⟩
  let p₀ : complement Δ K := ⟨p, hNoCut hp⟩
  have hxV : ConnectedComponents.mk x₀ = c := (componentImage_iff Δ K c x₀).mp (hOld hxOld)
  have hEq := ConnectedComponents.coe_eq_coe'.mpr
    (hXPre.subset_connectedComponent (show x₀ ∈ X from hxNew) (show p₀ ∈ X from hp))
  exact (componentImage_iff Δ K c p₀).mpr (hEq.trans hxV)

set_option maxHeartbeats 1500000 in
-- The two original periods share one lifted arc quartet in both cut systems.
/-- The specified actual two-crossing four-ended change has both original
reduced period products, with one common deck translation. -/
theorem actual_geometric_two_crossing_shared_words
    (e : Fin r) (hOmit : ∀ j : Fin r, j ∉ range ι ↔ j = e)
    (hNe : (D).edgeVertex (e,0) ≠ (D).edgeVertex (e,1))
    (hNe' : (cutData Δ κ' hI hS hD hf β).edgeVertex (e,0) ≠
      (cutData Δ κ' hI hS hD hf β).edgeVertex (e,1))
    (hKeep : κ' ∘ ι = κ ∘ ι) (hChange : κ' e ≠ κ e)
    (p q : OrbitSurface Δ) (hPQ : p ≠ q)
    (hTwo : Classes.trace Δ (κ' e) ∩ Classes.trace Δ (κ e) = {p,q}) :
    Nonempty (NativeFourEndedSwapWords Δ κ κ' e) := by
  have hMeet : (Classes.trace Δ (κ' e) ∩ Classes.trace Δ (κ e)).Nonempty := by
    rw [hTwo]
    exact ⟨p,mem_insert _ _⟩
  have hInside := actual_geometric_replacement_trace_in_omitted_chamber
    Δ κ κ' hi hs hd hD hf β ι e hOmit hKeep hMeet
  let o := Classes.representative Δ (κ e)
  let a := Classes.representative Δ (κ' e)
  have hTraceO : (primitiveLoop Δ o).trace = Classes.trace Δ (κ e) := primitive_loop_trace_image Δ o
  have hTraceA : (primitiveLoop Δ a).trace = Classes.trace Δ (κ' e) :=
    primitive_loop_trace_image Δ a
  have ha : (primitiveLoop Δ a).Simple := primitive_loop_simple_of_period_injective Δ a (hS e)
  have ho : (primitiveLoop Δ o).Simple := primitive_loop_simple_of_period_injective Δ o (hs e)
  have hClass : Classes.classOf Δ a ≠ κ e := by
    change Classes.classOf Δ (Classes.representative Δ (κ' e)) ≠ κ e
    rwa [Classes.class_representative]
  have hTwo' : (primitiveLoop Δ a).trace ∩ Classes.trace Δ (κ e) = {p,q} := by rwa [hTraceA]
  obtain ⟨s₀,s₁,t₀,t₁,b,d,U,V,hs01,hsP,hp₀,hq₀,hStart,hEnd,hYZ,hU,hV,hUF,hVF,hUV,
    hY,hZ,hYnc,hZnc⟩ :=
    actual_ordered_replacement_phases_in_original_chambers Δ κ hi hs hd hf β ι
      e hOmit hNe a ha (hTraceA.symm ▸ hInside) hClass p q hPQ hTwo'
  let K' := orderedCut Δ (κ' ∘ ι)
  let D' := cutData Δ κ' hI hS hD hf β
  let η' := componentEquiv Δ (κ' ∘ ι) (hI.comp ι.injective) (fun i => hS (ι i))
    (fun i j h => hD (ι i) (ι j) (ι.injective.ne h)) hf β
  let parent' := nativeOrderedParentLabel Δ κ' hI hS hD hf β ι
  let W' := componentImage Δ K' (η'.symm (parent' (D'.edgeVertex (e,0))))
  let z := lift Δ K ((η).symm (parent ((D).edgeVertex (e,0))))
  have hK : K' = K := congrArg (orderedCut Δ) hKeep
  have hz : z ∈ cutOpen Δ K := lift_mem Δ K _
  have hz' : z ∈ cutOpen Δ K' := hK.symm ▸ hz
  have hTraceIn : Classes.trace Δ (κ' e) ⊆ ambientComponentImage Δ K' z := by
    rw [hK]
    exact hInside
  have hEq : W e = W' := by
    calc
      W e = ambientComponentImage Δ K' z := by rw [hK]; rfl
      _ = W' := ordered_cuff_coarse_chamber_eq_of_trace_sub Δ κ' hI hS hD hf β ι
        e hOmit z hz' hTraceIn
  have hoInside : (primitiveLoop Δ o).trace ⊆ W' := by
    rw [← hEq, hTraceO,
      native_ordered_single_cuff_chamber_decomposition Δ κ hi hs hd hf β ι e hOmit]
    exact subset_union_right
  have hBoth : (primitiveLoop Δ o).trace ∩ Classes.trace Δ (κ' e) =
      {π (o.axis s₀),π (o.axis s₁)} := by
    rw [hTraceO,inter_comm,hTwo,hp₀,hq₀]
  have hDistinct : Classes.classOf Δ a ≠ Classes.classOf Δ o := by
    change Classes.classOf Δ a ≠ Classes.classOf Δ (Classes.representative Δ (κ e))
    simpa only [a, Classes.class_representative] using hChange
  have hAt : π (o.axis s₀) ∈ (primitiveLoop Δ a).trace ∩ (primitiveLoop Δ o).trace := by
    rw [hTraceA,hTraceO,hTwo,hp₀]
    exact mem_insert _ _
  have hBack : CrossAt (Classes.trace Δ (κ' e)) (primitiveLoop Δ o).trace (π (o.axis s₀)) := by
    rw [← hTraceA]
    exact primitive_crossAt_of_distinct_class Δ a o ha ho hDistinct _ hAt
  let γ := d⁻¹*b
  let go := (deckEquiv Δ).symm o.deck
  let gn := b*(deckEquiv Δ).symm a.deck*b⁻¹
  let X := d
  let Y := d⁻¹*go⁻¹
  let Z := go*(gn⁻¹*d)
  let U' := ((γ⁻¹ : Δ) : SL(2, ℝ)) • o.axis ((s₁+s₀)/2)
  let V' := ((γ⁻¹ : Δ) : SL(2, ℝ)) • o.axis ((s₁+(s₀+o.period))/2)
  obtain ⟨hU',hV',hUF',hVF',hUV',hX',hY'⟩ :=
    actual_reversed_replacement_factors_in_original_chambers Δ κ' hI hS hD hf β ι
      e hOmit hNe' o ho hoInside s₀ s₁ t₀ t₁ hs01 hsP b d hStart hEnd hBoth hBack
  have hXY : X*Y = go⁻¹ := by dsimp [X,Y]; group
  have hReduced := actual_reversed_replacement_factors_not_cuff_powers Δ o a
    hDistinct s₀ s₁ t₀ t₁ hs01 hsP b d hStart hEnd
  have hMeetLift : (axisLift Δ (κ e) 1 ∩ axisLift Δ (κ' e) γ).Nonempty := by
    refine ⟨o.axis s₁,?_,?_⟩
    · refine ⟨o.axis s₁,mem_range_self _,?_⟩
      change (((1 : Δ) : SL(2, ℝ)) • o.axis s₁) = _
      rw [Subgroup.coe_one,one_smul]
    · refine ⟨a.axis t₁,mem_range_self _,?_⟩
      change (((d⁻¹*b : Δ) : SL(2, ℝ)) • a.axis t₁) = _
      rw [Subgroup.coe_mul,mul_smul,hEnd,Subgroup.coe_inv,inv_smul_smul]
  exact ⟨⟨X,Y,Z,γ,U,V,U',V',hXY,hYZ,hU,hV,hUF,hVF,hUV,hY,hZ,hYnc,hZnc,
    hU',hV',hUF',hVF',hUV',hX',hY',hReduced.1,hReduced.2,hMeetLift⟩⟩

end WP.V5.BoundaryRelabelProposal
