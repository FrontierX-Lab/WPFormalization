import Papers.WP.Proof.Geometry.ActualIntrinsicShoreSegment
import Papers.WP.Proof.Geometry.ActualSelfSewnSegmentCrossAt
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualSingleCuffGeodesicCrossings
import Papers.WP.Proof.Geometry.ActualOrderedCoarseGenus

/-! The two signed incidences of one original loop cuff give an actual
embedded transversal on the original quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut

open PrimitiveAxisBridge ConvexDomain Axial
open GlobalFactory WP.Geometry.HyperbolicCusps
open WP.External.ShortLoopStraighteningGeometry
open WP.V5.Local.ConformalWitness.IntersectionCandidate

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  {n r : ℕ} (κ : Fin r → Classes.Primitive Δ) (hi : Injective κ)
  (hs : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ i)).axis)
    (Ico 0 (Classes.length Δ (κ i))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Δ)

local notation "F" => orderedCut Δ κ
local notation "hS" => orderedCut_simple Δ κ hs
local notation "hD" => orderedCut_disjoint Δ κ hd
local notation "D" => cutData Δ κ hi hs hd hf β
local notation "α" => componentEquiv Δ κ hi hs hd hf β
local notation "E" => markedSideEquiv Δ κ hi hs hd
local notation "π" => OrbitSurface.projection Δ

private theorem boundary_component_has_actual_point_over
    (v : Components Δ F) (b : ConnectedComponents
      (boundary (pieceGroup Δ F (lift Δ F v)) (pieceDomain Δ F (lift Δ F v))))
    (p : OrbitSurface Δ) (hp : p ∈ Classes.trace Δ (κ ((E ⟨v, b⟩).1))) :
    let z := lift Δ F v
    let K := pieceGroup Δ F z
    let C := pieceDomain Δ F z
    ∃ (x : ℍ) (hx : x ∈ frontier C), π x = p ∧
      ConnectedComponents.mk
        (boundaryProjection K C (pieceDomain_invariant Δ F z)
          (pieceDomain_closed Δ F z) ⟨x, hx⟩) = b := by
  dsimp only
  let z := lift Δ F v
  let hz := lift_mem Δ F v
  let K := pieceGroup Δ F z
  let C := pieceDomain Δ F z
  let q := boundaryProjection K C (pieceDomain_invariant Δ F z) (pieceDomain_closed Δ F z)
  let I := boundaryComponentLift Δ F hS hD z hz b
  let P := liftFrame Δ I.val.1.val I.val.2
  have hI := boundaryComponentLift_spec Δ F hS hD z hz b
  have hSig := catalog_signature Δ F hS hD z hz I
  rw [hI] at hSig
  have hClass : κ ((E ⟨v, b⟩).1) = I.val.1.val :=
    (markedSideEquiv_forward Δ κ hi hs hd v b).trans
      (congrArg (fun q : F × Bool => q.1.val) hSig)
  have hP : range (conjugateAxis P) ⊆ frontier C := by
    rw [← axisLift_eq_normalized]
    exact I.property
  rw [hClass, ← projection_axisLift Δ _ I.val.2] at hp
  obtain ⟨x, hx, hxπ⟩ := hp
  have hxF := I.property hx
  obtain ⟨t, ht⟩ : x ∈ range (conjugateAxis P) :=
    (axisLift_eq_normalized Δ I.val.1.val I.val.2) ▸ hx
  have hPoint := boundaryCutLiftPoint_mem_trace Δ F z I
  have hMem := (boundaryLineTrace_mem_iff K C (pieceDomain_invariant Δ F z)
    (pieceDomain_closed Δ F z) P hP (q ⟨x, hxF⟩)).mpr ⟨t, congrArg (OrbitSurface.projection K) ht⟩
  have hEq := boundaryLineTrace_eq_component K C (pieceDomain_invariant Δ F z)
    (pieceDomain_closed Δ F z) (pieceDomain_locallyGeodesicBoundary Δ F hS hD z hz)
    P hP (boundaryCutLiftPoint Δ F z I) hPoint
  have hConn : q ⟨x, hxF⟩ ∈ connectedComponent (boundaryCutLiftPoint Δ F z I) := hEq ▸ hMem
  refine ⟨x, hxF, hxπ, ?_⟩
  rw [← hI]
  exact (ConnectedComponents.coe_eq_coe.mpr (connectedComponent_eq hConn)).symm

/-- The same original cuff trace occurs on two different intrinsic
boundary components of its loop vertex. They supply one embedded
original loop, meeting the old cuff at one point and disjoint from
every retained cuff. -/
theorem exists_native_loop_cuff_single_crossing_transversal
    (e : Fin r) (hLoop : (D).edgeVertex (e, 0) = (D).edgeVertex (e, 1)) :
    ∃ (f : ClosedLoop (OrbitSurface Δ)) (p : OrbitSurface Δ), f.Simple ∧
      p ∈ Classes.trace Δ (κ e) ∧ f.trace ∩ Classes.trace Δ (κ e) = {p} ∧
      SingleCrossing (FreeLoops.primitiveLoop Δ (Classes.representative Δ (κ e))) f ∧
      ∀ j, j ≠ e → Disjoint f.trace (Classes.trace Δ (κ j)) := by
  classical
  have hv : ((E).symm (e, 0)).1 = ((E).symm (e, 1)).1 := (α).injective hLoop
  generalize h₀ : (E).symm (e, 0) = s₀ at hv
  generalize h₁ : (E).symm (e, 1) = s₁ at hv
  obtain ⟨v₀, b₀⟩ := s₀
  obtain ⟨v₁, b₁⟩ := s₁
  change v₀ = v₁ at hv
  subst v₁
  have hB : b₀ ≠ b₁ := by
    intro h
    have he : (E).symm (e, 0) = (E).symm (e, 1) :=
      h₀.trans ((congrArg (fun b => Sigma.mk v₀ b) h).trans h₁.symm)
    exact zero_ne_one (congrArg Prod.snd ((E).symm.injective he))
  have hE₀ : E ⟨v₀, b₀⟩ = (e, 0) := h₀ ▸ (E).apply_symm_apply (e, 0)
  have hE₁ : E ⟨v₀, b₁⟩ = (e, 1) := h₁ ▸ (E).apply_symm_apply (e, 1)
  let p := π ((Classes.representative Δ (κ e)).axis 0)
  have hp : p ∈ Classes.trace Δ (κ e) := ⟨_, mem_range_self 0, rfl⟩
  have hp₀ : p ∈ Classes.trace Δ (κ (E ⟨v₀, b₀⟩).1) := by rwa [hE₀]
  have hp₁ : p ∈ Classes.trace Δ (κ (E ⟨v₀, b₁⟩).1) := by rwa [hE₁]
  obtain ⟨x, hx, hpx, hX⟩ := boundary_component_has_actual_point_over Δ κ hi hs hd v₀ b₀ p hp₀
  obtain ⟨y, hy, hpy, hY⟩ := boundary_component_has_actual_point_over Δ κ hi hs hd v₀ b₁ p hp₁
  let z := lift Δ F v₀
  let K := pieceGroup Δ F z
  let C := pieceDomain Δ F z
  let q := boundaryProjection K C (pieceDomain_invariant Δ F z) (pieceDomain_closed Δ F z)
  have hNe : ConnectedComponents.mk (q ⟨x, hx⟩) ≠ ConnectedComponents.mk (q ⟨y, hy⟩) :=
    fun he => hB (hX.symm.trans (he.trans hY))
  obtain ⟨f, a, ℓ, δ, hℓ, ha, h₀, hδ, hInside, hDistinct, hMap, hSimple, hOnly⟩ :=
    exists_original_sewn_segment_loop_from_two_shore_points Δ F hS hD (lift Δ F v₀)
      (lift_mem Δ F v₀) x y hx hy hNe (hpx.trans hpy.symm)
  let tUnit (t : ℝ) (ht : t ∈ Icc 0 ℓ) : unitInterval :=
    ⟨t / ℓ, div_nonneg ht.1 hℓ.le, (div_le_one hℓ).mpr ht.2⟩
  have tUnit_scale (t : ℝ) (ht : t ∈ Icc 0 ℓ) : ℓ * (tUnit t ht).val = t := by
    change ℓ * (t / ℓ) = t
    field_simp
  have hFibre : InjOn (π ∘ a) (Ico 0 ℓ) := by
    intro t ht u hu he
    let t' := tUnit t ⟨ht.1, ht.2.le⟩
    let u' := tUnit u ⟨hu.1, hu.2.le⟩
    have ht' : t' ∈ Ico (0 : unitInterval) 1 :=
      ⟨t'.property.1, (div_lt_one hℓ).mpr ht.2⟩
    have hu' : u' ∈ Ico (0 : unitInterval) 1 :=
      ⟨u'.property.1, (div_lt_one hℓ).mpr hu.2⟩
    have hEq : f.map t' = f.map u' := by
      rw [hMap, hMap, tUnit_scale t ⟨ht.1, ht.2.le⟩, tUnit_scale u ⟨hu.1, hu.2.le⟩]
      exact he
    have htu := congrArg (fun v : unitInterval => ℓ * v.val) (hSimple ht' hu' hEq)
    exact (tUnit_scale t ⟨ht.1, ht.2.le⟩).symm.trans
      (htu.trans (tUnit_scale u ⟨hu.1, hu.2.le⟩))
  have hTrace : f.trace = (π ∘ a) '' Icc 0 ℓ := by
    ext w
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨ℓ * t.val, ⟨mul_nonneg hℓ.le t.property.1, ?_⟩, (hMap t).symm⟩
      simpa only [mul_one] using mul_le_mul_of_nonneg_left t.property.2 hℓ.le
    · rintro ⟨t, ht, rfl⟩
      refine ⟨tUnit t ht, ?_⟩
      rw [hMap, tUnit_scale t ht]
      rfl
  have hSub (j : Fin r) : Classes.trace Δ (κ j) ⊆ cutTrace Δ F := fun _ h =>
    ⟨κ j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, h⟩
  have hCutE : κ e ∈ F := Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩
  have hCross := actual_self_sewn_segment_crossAt_named_cuff Δ F hS hD (lift Δ F v₀)
    (lift_mem Δ F v₀) a ha ℓ hℓ (h₀ ▸ hx) hInside hDistinct δ hδ hFibre (κ e) hCutE
    (show π (a 0) ∈ _ by rwa [h₀, hpx])
  rw [← hTrace, h₀, hpx] at hCross
  have hCuffTrace : (FreeLoops.primitiveLoop Δ (Classes.representative Δ (κ e))).trace =
    Classes.trace Δ (κ e) := WP.V5.BoundaryRelabelProposal.primitive_loop_trace_image Δ _
  have hMeet : f.trace ∩ Classes.trace Δ (κ e) = {p} := by
    ext q
    constructor
    · rintro ⟨hF, hE⟩
      have h : q ∈ ({π x} : Set (OrbitSurface Δ)) := hOnly ▸ ⟨hF, hSub e hE⟩
      simpa only [hpx] using h
    · intro h
      have hq : q = p := mem_singleton_iff.mp h
      subst q
      have h : p ∈ f.trace ∩ cutTrace Δ F := hOnly.symm ▸
        (hpx.symm ▸ (mem_singleton p : p ∈ ({p} : Set (OrbitSurface Δ))))
      exact ⟨h.1, hp⟩
  have hOnce : SingleCrossing (FreeLoops.primitiveLoop Δ (Classes.representative Δ (κ e))) f := by
    refine ⟨p, ?_, ?_⟩
    · rw [hCuffTrace, inter_comm (Classes.trace Δ (κ e)), hMeet]
    · simpa only [hCuffTrace] using hCross
  refine ⟨f, p, hSimple, hp, hMeet, hOnce, fun j hj => Set.disjoint_left.mpr ?_⟩
  intro q hF hJ
  have h : q ∈ ({π x} : Set (OrbitSurface Δ)) := hOnly ▸ ⟨hF, hSub j hJ⟩
  obtain rfl : q = p := hpx ▸ mem_singleton_iff.mp h
  exact Set.disjoint_left.mp (hd j e hj) hJ hp

/-- The original self-loop cuff has an embedded transversal whose only
intersection with the whole reference cut is one point on that cuff. -/
theorem exists_native_loop_cuff_simple_named_transversal
    (e : Fin r) (hLoop : (D).edgeVertex (e, 0) = (D).edgeVertex (e, 1)) :
    ∃ (f : ClosedLoop (OrbitSurface Δ)) (p : OrbitSurface Δ), f.Simple ∧
      p ∈ Classes.trace Δ (κ e) ∧ f.trace ∩ Classes.trace Δ (κ e) = {p} ∧
      ∀ j, j ≠ e → Disjoint f.trace (Classes.trace Δ (κ j)) := by
  obtain ⟨f, p, hSimple, hp, hMeet, _, hOther⟩ :=
    exists_native_loop_cuff_single_crossing_transversal Δ κ hi hs hd hf β e hLoop
  exact ⟨f, p, hSimple, hp, hMeet, hOther⟩

end WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut
