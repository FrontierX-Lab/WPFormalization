import Papers.WP.Proof.Geometry.ActualCoreDoubleSeam.Surface
import Papers.WP.Proof.Geometry.ActualFiniteCutCompactCore
import Papers.WP.Proof.Geometry.ActualFiniteCutCuspDeformation

/-! A finite-area convex core with compact geodesic boundary has a compact
truncation by the original subgroup's finite family of deep parabolic ends. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.CoreDoubleSeam

open WP.Geometry.HyperbolicModel ConvexDomain PrimitiveAxisBridge
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicCompactCore

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Work in the actual even double and transfer both the compact truncation
and finite cusp set through literal equality of the seam group and domain. -/
theorem finite_area_convex_core_parabolic_truncation
    (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
    (hgeo : LocallyGeodesicBoundary C) (o : ℍ) (ho : o ∈ interior C)
    (hB : IsCompact (boundary Γ C)) (hArea : OrbitSurface.area Γ (imageDomain Γ C) ≠ ⊤) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 4 ∧
      IsCompact (imageDomain Γ C \ parabolicThinPart Γ ε) ∧
      Finite (ParabolicCuspClass Γ) ∧
      parabolicThinPart Γ ε ⊆ interior (imageDomain Γ C) := by
  let Δ := wallEvenSL Γ C o ho
  let : DiscreteTopology Δ := wallEvenSL_discrete Γ C hInv hc hconv hgeo o ho
  let : IsCancelSMul Δ ℍ := wallEvenSL_free Γ C hInv hc hconv hgeo o ho
  let F := seamClasses Γ C hInv hc hconv hgeo o ho hB
  have hCut : o ∈ FiniteCut.cutOpen Δ F :=
    interior_subset_cutOpen Γ C hInv hc hconv hgeo o ho hB ho
  have hDouble := CoreCatalogue.even_finite_area Γ C hInv hc hconv hgeo o ho hArea
  have hSimple := seamClasses_simple Γ C hInv hc hconv hgeo o ho hB
  have hDisjoint := seamClasses_disjoint Γ C hInv hc hconv hgeo o ho hB
  let ε := FiniteCut.finiteCutCoreDepth Δ F o hCut
  refine ⟨ε, FiniteCut.finiteCutCoreDepth_pos Δ F o hCut,
    FiniteCut.finiteCutCoreDepth_lt_quarter Δ F o hCut, ?_⟩
  let G := FiniteCut.pieceGroup Δ F o
  let A := FiniteCut.pieceDomain Δ F o
  let Q (H : Subgroup SL(2, ℝ)) (D : Set ℍ) : Prop :=
    IsCompact (imageDomain H D \ parabolicThinPart H ε) ∧
    Finite (ParabolicCuspClass H) ∧ parabolicThinPart H ε ⊆ interior (imageDomain H D)
  have hG : G = Γ := pieceGroup_eq Γ C hInv hc hconv hgeo o ho hB
  have hA : A = C := pieceDomain_eq Γ C hInv hc hconv hgeo o ho hB
  have hTrunc : Q G A := by
    have hK := FiniteCut.finiteCutCompactCore_compact Δ F o hCut hDouble hSimple hDisjoint
    have hK_eq : FiniteCut.finiteCutCompactCore Δ F o hCut =
        (Subtype.val : Space G A → OrbitSurface G) ⁻¹' (parabolicThinPart G ε)ᶜ := by
      rw [← compl_inj_iff, FiniteCut.finiteCutCompactCore_complement, ← preimage_compl, compl_compl]
    rw [hK_eq] at hK
    have hImage := hK.image (f := Subtype.val) continuous_subtype_val
    rw [Set.image_preimage_eq_inter_range, Subtype.range_coe] at hImage
    have hFin : Finite (ParabolicCuspClass G) := FiniteCut.finite_finiteCutCuspClasses Δ F o hCut hDouble
    have hInside : parabolicThinPart G ε ⊆ imageDomain G A := by
      rw [parabolicThinPart_eq_cuspClassRegions]
      intro q hq
      obtain ⟨c, hc⟩ := mem_iUnion.mp hq
      exact (FiniteCut.finiteCut_core_cusp_support Δ F o hCut c) (subset_closure hc)
    exact ⟨by simpa only [Set.sdiff_eq, Set.inter_comm] using hImage, hFin,
      interior_maximal hInside (isOpen_parabolicThinPart G ε)⟩
  exact hG ▸ hA ▸ hTrunc

end WP.V5.Stage1.CoreDoubleSeam
