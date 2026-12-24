import Papers.WP.Proof.Geometry.ActualPieceCollarIncidence.ActualMeetingCollarFrontier

/-! The SAME genuinely trimmed piece has nonempty interior even when its
physical-boundary type is empty. In that case a meeting collar would create
an actual boundary component, so the trimmed domain is exactly unchanged. -/

noncomputable section

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FermiCollar

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain

theorem actual_trimmed_piece_interior_nonempty (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))
    (z : ℍ) (hz : z ∈ cutOpen Gamma F) (b : ℝ)
    (hb : ∀ c ∈ F, Classes.length Gamma c < b) (hsmall : b ≤ (2 * Real.exp 1)⁻¹) :
    (interior (actualTrimmedPieceDomain Gamma F z b)).Nonempty := by
  classical
  let K := ConnectedComponents (boundary (pieceGroup Gamma F z) (pieceDomain Gamma F z))
  by_cases hK : Nonempty K
  · exact actual_native_boundary_trimmed_interior_nonempty Gamma F hs hd z hz hK.some b hb hsmall
  · have he : actualTrimmedPieceDomain Gamma F z b = pieceDomain Gamma F z := by
      apply Subset.antisymm (actualTrimmedPieceDomain_subset Gamma F z b)
      intro x hx
      refine ⟨hx, ?_⟩
      intro hm
      obtain ⟨c, hm⟩ := mem_iUnion.mp hm
      obtain ⟨hc, hmc⟩ := mem_iUnion.mp hm
      obtain ⟨delta, hdelta⟩ := actual_meeting_collar_has_boundary_lift Gamma F hs hd z hz c hc
        b (hb c hc) hsmall x hx hmc
      let i : BoundaryCutLift Gamma F z := ⟨(⟨c, hc⟩, delta), hdelta⟩
      exact hK ⟨boundaryCutLiftComponent Gamma F z i⟩
    rw [he]
    exact pieceDomain_interior_nonempty Gamma F z hz

end WP.V5.Stage1.FermiCollar
