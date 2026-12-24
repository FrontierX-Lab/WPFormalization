import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.ActualReturningDoublePeriod
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.ActualOrientedReturningBoundaryCycles

/-! The signed original same-shore interval has the actual three
oriented boundary walks in the same physical doubled chamber. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicModel.FiniteCut

open WP.External.HyperbolicPacking WP.External.ShortRegularNeighborhoodGeometry
open WP.Critical.ShortConfiguration WP.V5.Stage1.LeafNeighborhood
open WP.V5.Stage1.CoreDoubleSeam WP.V5.Stage1.SupportRelativeCandidate
open PrimitiveAxisBridge ConvexDomain Axial

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "hI" => pieceDomain_invariant Δ F z
local notation "hC" => pieceDomain_closed Δ F z
local notation "hK" => pieceDomain_geodesicallyConvex Δ F z
local notation "hG" => pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz
local notation "hZ" => component_subset_interior_domain Δ F z (mem_cutComponent Δ F z hz)
local notation "E" => wallEvenSL Γ C z hZ
local notation "hB" => selected_piece_boundary_isCompact Δ F hs hd z hz
local notation "T" => seamClasses Γ C hI hC hK hG z hZ hB
local notation "π" => OrbitSurface.projection E

open _root_.Classical in
set_option maxHeartbeats 1500000 in
-- Compare the two literal seam coordinates in one physical double before constructing the ribbon.
/-- A physical signed return supplies its three oriented collar boundary
walks on the true doubled surface with the literal original arc unchanged. -/
theorem actual_signed_return_has_oriented_doubled_spine
    (c : Classes.Primitive Δ) (hc : c ∈ F) (a : ActualSignedCutReturn Δ F z c) :
    let : DiscreteTopology E := wallEvenSL_discrete Γ C hI hC hK hG z hZ
    let : IsCancelSMul E ℍ := wallEvenSL_free Γ C hI hC hK hG z hZ
    let L := Classes.length Δ c
    ∃ (d : DoubledSeamReturn E T C) (u : ℝ → ℍ) (b : ℝ)
      (N : EmbeddedNetwork.{0, 0} (OrbitSurface E)) (D : NeighborhoodData N)
      (M : RecordedThreeEdges N ![0, b, 0] ![b, L, a.length]
        ![π ∘ u, π ∘ u, π ∘ a.segment]),
      d.segment = a.segment ∧ d.length = a.length ∧
      axisLift Δ c a.firstLift = axisLift E d.cuff d.firstLift ∧
      axisLift Δ c a.lastLift = axisLift E d.cuff d.lastLift ∧
      Isometry u ∧ range u = axisLift Δ c a.firstLift ∧ Periodic (π ∘ u) L ∧
      InjOn (OrbitSurface.projection Δ ∘ u) (Ico 0 L) ∧
      0 < b ∧ b < L ∧ u 0 = a.segment 0 ∧ π (u b) = π (a.segment a.length) ∧
      N.support = d.support ∧ NeighborhoodSpineCollars D ∧
      N.vertices.card = 2 ∧ Nat.card N.Edge = 3 ∧
      ∃ i : Fin 3 ≃ D.rotation.BoundaryCycle N, ∀ j,
        D.rotation.cycleDarts N (i j) =
          {(M.index.prodCongr (Equiv.refl Bool)) (returningSameShoreBoundaryDarts (j,false)),
           (M.index.prodCongr (Equiv.refl Bool)) (returningSameShoreBoundaryDarts (j,true))} := by
  dsimp only
  let : DiscreteTopology E := wallEvenSL_discrete Γ C hI hC hK hG z hZ
  let : IsCancelSMul E ℍ := wallEvenSL_free Γ C hI hC hK hG z hZ
  let L := Classes.length Δ c
  obtain ⟨d,hSeg,hLen,hF₀,hF₁,_⟩ :=
    actual_signed_return_readout_in_piece_double_with_axes Δ F hs hd z hz c hc a
  let g := a.firstLift
  let j := a.lastLift
  let P₀ := actualInwardReturningFrame Δ z c g
  let P₁ := actualInwardReturningFrame Δ z c j
  have hRange₀ : range (conjugateAxis P₀) = axisLift Δ c g :=
    actual_inward_returning_frame_range Δ z c g
  have hRange₁ : range (conjugateAxis P₁) = axisLift Δ c j :=
    actual_inward_returning_frame_range Δ z c j
  obtain ⟨s₀,hs₀⟩ := hRange₀.symm ▸ a.first
  obtain ⟨s₁,hs₁⟩ := hRange₁.symm ▸ a.last
  let u (t : ℝ) := conjugateAxis P₀ (s₀+t)
  have hu : Isometry u := (isometry_conjugateAxis _).comp (isometry_add_left s₀)
  obtain ⟨hPer,hInj⟩ := actual_inward_returning_cuff_double_period Δ F hs hd z hz c hc
    g a.first_frontier s₀
  have hRange : range u = axisLift Δ c g := by
    rw [← hRange₀]
    have hOnto : Surjective (fun x : ℝ => s₀+x) := fun x => ⟨x-s₀,by ring⟩
    change range (conjugateAxis P₀ ∘ (fun x : ℝ => s₀+x)) = _
    exact hOnto.range_comp _
  let q := j*g⁻¹
  have hStab : q ∈ pieceStabilizer Δ F z :=
    cutLift_same_side_mem_pieceStabilizer Δ F hs hd z hz c hc g j
      a.first_frontier a.last_frontier a.same_side
  let qΓ : Γ := ⟨q,Subgroup.mem_map.mpr ⟨q,hStab,rfl⟩⟩
  let qE : E := wallEvenSLInclusion Γ C z hZ qΓ
  have hPQ : P₁ = (qE : SL(2, ℝ)) * P₀ :=
    actual_inward_returning_frame_same_side_translate Δ z c g j a.same_side
  have hL : 0 < L := Classes.length_pos Δ c
  let b := toIcoMod hL 0 (s₁-s₀)
  have hb : b ∈ Ico 0 L := toIcoMod_mem_Ico' hL (s₁-s₀)
  let f := π ∘ u
  have hf : Periodic f L := hPer
  have hShift (t : ℝ) : f (s₁-s₀+t) = f (b+t) := by
    let n := toIcoDiv hL 0 (s₁-s₀)
    have hPhase : s₁-s₀+t = b+t+n • L := by
      have hh := self_sub_toIcoMod hL 0 (s₁-s₀)
      change s₁-s₀-b = n • L at hh
      linarith only [hh]
    rw [hPhase]
    exact hf.zsmul n _
  have hFrame (t : ℝ) : π (conjugateAxis P₁ (s₁+t)) = π (u (b+t)) := by
    calc
      π (conjugateAxis P₁ (s₁+t)) = π ((qE : SL(2, ℝ)) • conjugateAxis P₀ (s₁+t)) := by
        rw [hPQ]
        simp only [conjugateAxis,mul_smul]
      _ = π (conjugateAxis P₀ (s₁+t)) := OrbitSurface.projection_smul E qE _
      _ = f (s₁-s₀+t) := by
        change _ = π (conjugateAxis P₀ (s₀+(s₁-s₀+t)))
        rw [show s₀+(s₁-s₀+t) = s₁+t by ring]
      _ = _ := hShift t
  have hStart : u 0 = a.segment 0 := by
    dsimp [u]
    rw [add_zero,hs₀]
  have hA₀ : π (a.segment 0) = π (u 0) := congrArg π hStart.symm
  have hA₁ : π (a.segment a.length) = π (u b) := by
    have h := hFrame 0
    simpa only [add_zero,hs₁] using h
  have hArc : InjOn (π ∘ a.segment) (Icc 0 a.length) := by
    rw [← hLen,← hSeg]
    exact d.simple
  have hbPos : 0 < b := lt_of_le_of_ne hb.1 (fun he => by
    have h := hA₁
    rw [← he] at h
    exact a.length_pos.ne (hArc ⟨le_rfl,a.length_pos.le⟩ ⟨a.length_pos.le,le_rfl⟩
      (hA₀.trans h.symm)))
  have hOuter : range (π ∘ u) = Classes.trace E d.cuff := by
    rw [range_comp,hRange,hF₀,projection_axisLift]
  have hAway (t : ℝ) (ht : t ∈ Ioo 0 a.length) :
      π (a.segment t) ∉ range (π ∘ u) := by
    rw [hOuter]
    intro he
    have hInt := component_subset_interior_domain Δ F z (a.open_segment t ht)
    exact interior_subset_cutOpen Γ C hI hC hK hG z hZ hB hInt ⟨d.cuff,d.cuff_mem,he⟩
  have hNeg₀ (t : ℝ) (ht : t ∈ Ioo 0 a.length) : (P₀⁻¹ • a.segment t).re < 0 :=
    actual_inward_returning_frame_negative Δ F z hz c hc g _ (a.open_segment t ht)
  have hNeg₁ (t : ℝ) (ht : t ∈ Ioo 0 a.length) : (P₁⁻¹ • a.segment (a.length-t)).re < 0 :=
    actual_inward_returning_frame_negative Δ F z hz c hc j _
      (a.open_segment _ ⟨by linarith [ht.2],by linarith [ht.1]⟩)
  obtain ⟨N,D,M,hN,_,hColl,hV,hEdge,hCycles⟩ :=
    exists_actual_oriented_returning_boundary_cycles E u a.segment hu a.isometry L b a.length
      hbPos hb.2 a.length_pos hPer hInj hArc hA₀ hA₁ hAway P₀ P₁ s₀ s₁ hs₀.symm hs₁.symm
      (fun t => rfl) hFrame hNeg₀ hNeg₁ univ isOpen_univ (subset_univ _)
  have hFinal : N.support = d.support := by
    change N.support = Classes.trace E d.cuff ∪ (π ∘ d.segment) '' Icc 0 d.length
    rw [hSeg,hLen,hN,hOuter]
  exact ⟨d,u,b,N,D,M,hSeg,hLen,hF₀,hF₁,hu,hRange,hPer,
    (actual_inward_returning_cuff_period Δ z c g s₀ (hs c hc)).2,hbPos,hb.2,hStart,hA₁.symm,
    hFinal,hColl,hV,hEdge,hCycles⟩

end WP.Geometry.HyperbolicModel.FiniteCut
