import Papers.WP.Proof.Geometry.ActualClosestLiftIntrinsicArc
import Papers.WP.Proof.Geometry.ActualPieceBoundaryNearestPair

/-! A shortest boundary contact among lifts of one actual cut piece, even
when the ambient shortest contact is in a different cut component. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric
open scoped MatrixGroups UpperHalfPlane

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain Axial
open WP.V5.Stage1.FirstExteriorArc

variable (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ] [DiscreteTopology Γ]
variable (F : Finset (Classes.Primitive Γ))
variable (hs : ∀ c ∈ F,
  InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
    (Ico 0 (Classes.length Γ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Γ c) (Classes.trace Γ d))
variable (z : ℍ) (hz : z ∈ cutOpen Γ F)

local notation "Π" => pieceGroup Γ F z
local notation "C" => pieceDomain Γ F z
local notation "S" => pieceBoundaryLiftLines Γ F z

section

include hs hd hz

private theorem exists_piece_boundary_lift_of_frontier (x : ℍ) (hx : x ∈ frontier C) :
    ∃ L ∈ S, x ∈ L := by
  have hCut := pieceDomain_frontier_subset_cut Γ F z hz hx
  rw [upstairsCut_eq_union] at hCut
  obtain ⟨L,hL⟩ := mem_iUnion.mp hCut
  obtain ⟨hS, hxL⟩ := mem_iUnion.mp hL
  obtain ⟨c,hc,g,rfl⟩ := hS
  exact ⟨_,⟨⟨c,hc,g,rfl⟩,cut_lift_whole_frontier Γ F hs hd z hz c hc g x hxL hx⟩,hxL⟩

private theorem selected_piece_contact_arc_interior
    (A B : Set ℍ) (hA : A ∈ S) (hB : B ∈ S) (hAB : A ≠ B)
    (a : ℝ → ℍ) (ha : Isometry a) (ℓ : ℝ) (hℓ : 0 < ℓ) (h₀ : a 0 ∈ A) (h₁ : a ℓ ∈ B)
    (hMin : ∀ U ∈ S, ∀ V ∈ S, U ≠ V → ∀ x ∈ U, ∀ y ∈ V, ℓ ≤ dist x y) :
    ∀ t ∈ Ioo 0 ℓ, a t ∈ interior C := by
  intro t ht
  have htC : a t ∈ C := pieceDomain_geodesicallyConvex Γ F z a ha 0 ℓ
    ((pieceDomain_closed Γ F z).frontier_subset (hA.2 h₀))
    ((pieceDomain_closed Γ F z).frontier_subset (hB.2 h₁)) t
    (by rw [uIcc_of_le hℓ.le]; exact ⟨ht.1.le,ht.2.le⟩)
  by_contra h
  have hFront := (mem_frontier_iff_notMem_interior htC).mpr h
  obtain ⟨V,hV,htV⟩ := exists_piece_boundary_lift_of_frontier Γ F hs hd z hz (a t) hFront
  by_cases hAV : A = V
  · have h := hMin V hV B hB (hAV ▸ hAB) (a t) htV (a ℓ) h₁
    rw [ha.dist_eq,Real.dist_eq,abs_of_neg (sub_neg.mpr ht.2)] at h
    linarith only [h,ht.1]
  · have h := hMin A hA V hV hAV (a 0) h₀ (a t) htV
    rw [ha.dist_eq,dist_comm,Real.dist_eq,sub_zero,abs_of_pos ht.1] at h
    exact (not_le_of_gt ht.2) h

end

section

omit [DiscreteTopology ↥Γ]

set_option maxHeartbeats 800000 in
-- The shifted line has two points in the same actual convex open piece.
private theorem selected_piece_contact_endpoint_ne
    (A B : Set ℍ) (hA : A ∈ S) (hB : B ∈ S) (hAB : A ≠ B)
    (a : ℝ → ℍ) (ha : Isometry a) (ℓ : ℝ) (hℓ : 0 < ℓ) (h₀ : a 0 ∈ A) (h₁ : a ℓ ∈ B)
    (hMin : ∀ U ∈ S, ∀ V ∈ S, U ≠ V → ∀ x ∈ U, ∀ y ∈ V, ℓ ≤ dist x y)
    (hOpen : ∀ t ∈ Ioo 0 ℓ, a t ∈ interior C)
    (hComponent : interior C = cutComponent Γ F z) :
    OrbitSurface.projection Π (a 0) ≠ OrbitSurface.projection Π (a ℓ) := by
  intro he
  obtain ⟨δ,hδ⟩ := (OrbitSurface.projection_eq_iff Π (a 0) (a ℓ)).mp he
  obtain ⟨c,_,g,hAg⟩ := hA.1
  let P := liftFrame Γ c g
  have hRange : A = range (conjugateAxis P) := hAg.trans (axisLift_eq_normalized Γ c g)
  obtain ⟨u,hu⟩ := hRange.subset h₀
  have hLine := closest_contact_endpoint_transport_preserves_line Π S A B hA hB hAB a ha ℓ hℓ
    h₀ h₁ hMin P u hu hRange.symm.subset δ hδ (pieceBoundaryLiftLines_translate Γ F z δ hA)
  obtain ⟨q,hq⟩ := shift_of_line_preserved Π a ha δ hLine
  have hqℓ : q = ℓ := by
    have hEq := ha.injective ((hq 0).symm.trans hδ)
    simpa only [zero_add] using hEq
  have hδm : δ • a (-(ℓ/2)) = a (ℓ/2) := by
    change (δ : SL(2, ℝ)) • a (-(ℓ/2)) = _
    rw [hq,hqℓ,show -(ℓ/2)+ℓ = ℓ/2 by ring]
  have hPlus : a (ℓ/2) ∈ interior C := hOpen _ ⟨half_pos hℓ,half_lt_self hℓ⟩
  have hMinus : a (-(ℓ/2)) ∈ interior C := by
    rw [← preimage_interior Π C (pieceDomain_invariant Γ F z)] at hPlus ⊢
    change OrbitSurface.projection Π (a (-(ℓ/2))) ∈ interior (imageDomain Π C)
    rw [← OrbitSurface.projection_smul Π δ, hδm]
    exact hPlus
  rw [hComponent] at hPlus hMinus
  have h0Interior := cutComponent_geodesicallyConvex Γ F z a ha (-(ℓ/2)) (ℓ/2) hMinus hPlus 0
    (by rw [uIcc_of_le (by linarith only [hℓ])]; exact ⟨by linarith,by linarith⟩)
  exact (hA.2 h₀).2 (hComponent.symm ▸ h0Interior)

end

section

include hs hd hz

/-- A shortest contact of original boundary lifts in a prescribed cut piece
has an embedded closed projection on that same intrinsic cut surface. -/
theorem selected_piece_contact_arc_intrinsic_projection_injective
    (A B : Set ℍ) (hA : A ∈ S) (hB : B ∈ S) (hAB : A ≠ B)
    (a : ℝ → ℍ) (ha : Isometry a) (ℓ : ℝ) (hℓ : 0 < ℓ) (h₀ : a 0 ∈ A) (h₁ : a ℓ ∈ B)
    (hMin : ∀ U ∈ S, ∀ V ∈ S, U ≠ V → ∀ x ∈ U, ∀ y ∈ V, ℓ ≤ dist x y) :
    (∀ t ∈ Ioo 0 ℓ, a t ∈ interior C) ∧ InjOn (OrbitSurface.projection Π ∘ a) (Icc 0 ℓ) := by
  have hOpen := selected_piece_contact_arc_interior Γ F hs hd z hz A B hA hB hAB
    a ha ℓ hℓ h₀ h₁ hMin
  have hInj := closest_contact_arc_projected_interior_injective Π S A B hA hB hAB
    (fun δ => pieceBoundaryLiftLines_translate Γ F z δ hA) a ha ℓ h₀ h₁
    (fun t ht h => (hB.2 h).2 (hOpen t ht)) hMin
  have hNe := selected_piece_contact_endpoint_ne Γ F z A B hA hB hAB a ha ℓ hℓ h₀ h₁ hMin
    hOpen (pieceDomain_interior_eq_component Γ F z hz)
  have hEnd (t : ℝ) (ht : t ∈ Icc 0 ℓ) (hOut : t ∉ Ioo 0 ℓ) : t = 0 ∨ t = ℓ := by
    by_contra h
    push Not at h
    exact hOut ⟨lt_of_le_of_ne ht.1 h.1.symm,lt_of_le_of_ne ht.2 h.2⟩
  have hEndFront (t : ℝ) (ht : t ∈ Icc 0 ℓ) (hOut : t ∉ Ioo 0 ℓ) : a t ∈ frontier C := by
    rcases hEnd t ht hOut with rfl | rfl
    · exact hA.2 h₀
    · exact hB.2 h₁
  refine ⟨hOpen,?_⟩
  intro s hsc t htc he
  have hSame : a s ∈ frontier C ↔ a t ∈ frontier C := by
    rw [← preimage_frontier Π C (pieceDomain_invariant Γ F z)]
    change (OrbitSurface.projection Π ∘ a) s ∈ frontier (imageDomain Π C) ↔
      (OrbitSurface.projection Π ∘ a) t ∈ frontier (imageDomain Π C)
    rw [he]
  by_cases hso : s ∈ Ioo 0 ℓ
  · have hto : t ∈ Ioo 0 ℓ := by
      by_contra h'
      exact (hSame.mpr (hEndFront t htc h')).2 (hOpen s hso)
    exact hInj hso hto he
  · have hto : t ∉ Ioo 0 ℓ := fun h' => (hSame.mp (hEndFront s hsc hso)).2 (hOpen t h')
    rcases hEnd s hsc hso with rfl | rfl <;> rcases hEnd t htc hto with rfl | rfl
    · rfl
    · exact (hNe he).elim
    · exact (hNe he.symm).elim
    · rfl

/-- In every noncyclic original cut piece with a genuine geodesic boundary,
the optimal geodesic boundary contact gives an embedded intrinsic arc. -/
theorem exists_selected_piece_contact_arc
    (hNC : ¬ IsCyclic Π) (hFront : (frontier C).Nonempty) :
    ∃ A ∈ S, ∃ B ∈ S, A ≠ B ∧
      ∃ (a : ℝ → ℍ) (ℓ : ℝ), 0 < ℓ ∧ Isometry a ∧ a 0 ∈ A ∧ a ℓ ∈ B ∧
        (∀ U ∈ S, ∀ V ∈ S, U ≠ V → ∀ x ∈ U, ∀ y ∈ V, ℓ ≤ dist x y) ∧
        (∀ t ∈ Ioo 0 ℓ, a t ∈ interior C) ∧ InjOn (OrbitSurface.projection Π ∘ a) (Icc 0 ℓ) := by
  obtain ⟨w,hw⟩ := hFront
  obtain ⟨L,hL,_⟩ := exists_piece_boundary_lift_of_frontier Γ F hs hd z hz w hw
  have hPair := exists_distinct_piece_boundary_lifts_of_noncyclic Γ F hs z hNC ⟨L,hL⟩
  obtain ⟨A,hA,B,hB,hAB,x,hx,y,hy,hPos,hMin⟩ :=
    exists_actual_closest_distinct_piece_boundary_lift_pair Γ F hs hd z hz hPair
  obtain ⟨a,ha,hax,hay⟩ := exists_oriented_isometric_line x y (dist_pos.mp hPos)
  have h₀ : a 0 ∈ A := hax ▸ hx
  have h₁ : a (dist x y) ∈ B := by rwa [hay]
  refine ⟨A,hA,B,hB,hAB,a,dist x y,hPos,ha,h₀,h₁,hMin,?_⟩
  exact selected_piece_contact_arc_intrinsic_projection_injective Γ F hs hd z hz A B hA hB hAB
    a ha (dist x y) hPos h₀ h₁ hMin

end

end WP.Geometry.HyperbolicModel.FiniteCut
