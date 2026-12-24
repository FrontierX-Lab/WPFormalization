import Papers.WP.Proof.Geometry.ActualSelectedPieceContactArc
import Papers.WP.Proof.Geometry.ActualCoreDoubleSeam.Surface
import Papers.WP.Proof.Geometry.ActualFiniteCutCanonicalArea

/-! The selected original finite cut piece has a compact physical boundary.
Its actual geodesic double retains the closed projected contact arc. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain
open WP.V5.Stage1.CoreDoubleSeam WP.V5.Stage1.CompactCoreBoundary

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

/-- The genuine physical boundary is compact, by the selected component's
finite intrinsic family of original primitive periods. -/
theorem selected_piece_boundary_isCompact : IsCompact (boundary Π C) := by
  obtain ⟨K,hK,hKperiod⟩ := exists_pieceBoundaryLift_compact_periods Γ F hs hd z hz
  apply boundary_compact_of_projected_frontier Π C (pieceDomain_invariant Γ F z)
    (pieceDomain_closed Γ F z)
  have hEq := projected_frontier_eq Π C (pieceDomain_invariant Γ F z)
  have hCompact := hK.image (OrbitSurface.continuous_projection Π)
  apply hCompact.of_isClosed_subset (hEq.symm ▸ isClosed_frontier)
  rintro _ ⟨x,hx,rfl⟩
  have hCut := pieceDomain_frontier_subset_cut Γ F z hz hx
  rw [upstairsCut_eq_union] at hCut
  obtain ⟨L,hL⟩ := mem_iUnion.mp hCut
  obtain ⟨hLF,hxL⟩ := mem_iUnion.mp hL
  obtain ⟨c,hc,g,rfl⟩ := hLF
  have hFront := cut_lift_whole_frontier Γ F hs hd z hz c hc g _ hxL hx
  obtain ⟨δ,hδ⟩ := hKperiod _ ⟨⟨c,hc,g,rfl⟩,hFront⟩ x hxL
  exact ⟨δ • x,hδ,OrbitSurface.projection_smul Π δ x⟩

/-- Doubling the actual selected component retains the same embedded contact
arc on the original closed interval, with no identification of its two sides. -/
theorem selected_piece_contact_arc_embeds_in_actual_double
    (A B : Set ℍ) (hA : A ∈ S) (hB : B ∈ S) (hAB : A ≠ B)
    (a : ℝ → ℍ) (ha : Isometry a) (ℓ : ℝ) (hℓ : 0 < ℓ) (h₀ : a 0 ∈ A) (h₁ : a ℓ ∈ B)
    (hMin : ∀ U ∈ S, ∀ V ∈ S, U ≠ V → ∀ x ∈ U, ∀ y ∈ V, ℓ ≤ dist x y) :
    let hzI := component_subset_interior_domain Γ F z (mem_cutComponent Γ F z hz)
    let E := wallEvenSL Π C z hzI
    InjOn (OrbitSurface.projection E ∘ a) (Icc 0 ℓ) := by
  intro hzI E s hsI t htI he
  have hInv := pieceDomain_invariant Γ F z
  have hClosed := pieceDomain_closed Γ F z
  have hConv := pieceDomain_geodesicallyConvex Γ F z
  have hGeo := pieceDomain_locallyGeodesicBoundary Γ F hs hd z hz
  let : DiscreteTopology E := wallEvenSL_discrete Π C hInv hClosed hConv hGeo z hzI
  let : IsCancelSMul E ℍ := wallEvenSL_free Π C hInv hClosed hConv hGeo z hzI
  have hLeft : Function.Injective (wallLeftMap Π C z hzI) :=
    (wallOrbitMap_isometry Π C z hzI hInv hClosed hConv hGeo 1
      (wallGeneratedGroup Π C z hzI).one_mem).injective
  have hIn (r : ℝ) (hr : r ∈ Icc 0 ℓ) : a r ∈ C := hConv a ha 0 ℓ
    (hClosed.frontier_subset (hA.2 h₀)) (hClosed.frontier_subset (hB.2 h₁)) r
    (by rwa [uIcc_of_le hℓ.le])
  let p : C := ⟨a s,hIn s hsI⟩
  let q : C := ⟨a t,hIn t htI⟩
  have he' : wallLeftMap Π C z hzI (restrictedProjection Π C p) =
      wallLeftMap Π C z hzI (restrictedProjection Π C q) := by
    rw [wallLeftMap_restricted Π C z hzI p,wallLeftMap_restricted Π C z hzI q]
    exact he
  have hProj := congrArg Subtype.val (hLeft he')
  exact (selected_piece_contact_arc_intrinsic_projection_injective Γ F hs hd z hz
    A B hA hB hAB a ha ℓ hℓ h₀ h₁ hMin).2 hsI htI hProj

end

end WP.Geometry.HyperbolicModel.FiniteCut
