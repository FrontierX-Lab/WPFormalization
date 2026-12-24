import Papers.WP.Proof.Geometry.ActualNativeCollarCover.ActualNativeTubeCover

/-! The interior of the SAME original caller is covered by the interior of
its literal trimmed domain together with the genuine native boundary tubes.
Finite closure is used before widening by the original outer unit. -/

noncomputable section

open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut

theorem actual_trimmed_caller_native_tube_cover (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))
    (z : ℍ) (hz : z ∈ cutOpen Gamma F) (b : ℝ)
    (hb : ∀ c ∈ F, Classes.length Gamma c < b) (hsmall : b ≤ (2 * Real.exp 1)⁻¹)
    (x : ℍ) (hx : x ∈ interior (pieceDomain Gamma F z)) :
    x ∈ interior (actualTrimmedPieceDomain Gamma F z b) ∨
      ∃ k : ConnectedComponents (boundary (pieceGroup Gamma F z) (pieceDomain Gamma F z)),
        let i := boundaryComponentLift Gamma F hs hd z hz k
        let R := physicalTrimmingRadius (finiteCutBoundaryPeriod Gamma F hs hd z hz k) b
        OrbitSurface.projection (pieceGroup Gamma F z) x ∈
          OrbitSurface.projection (pieceGroup Gamma F z) ''
            ((actualCutLiftFermiChart Gamma i.val.1.val i.val.2).symm ''
              {p : Plane | |p.1| < R + 1}) := by
  classical
  by_cases htrim : x ∈ interior (actualTrimmedPieceDomain Gamma F z b)
  · exact Or.inl htrim
  right
  have hp : OrbitSurface.projection Gamma x ∈ closure (actualRemovedCollars Gamma F b) := by
    by_contra hn
    have hpi : OrbitSurface.projection Gamma x ∈ interior (actualTrimmedAmbient Gamma F b) := by
      simpa only [actualTrimmedAmbient, interior_compl, mem_compl_iff] using hn
    exact htrim (mem_actualTrimmedPieceDomain_interior Gamma F z b hx hpi)
  let S := ⋃ c ∈ F, {q : OrbitSurface Gamma | infDist q (Classes.trace Gamma c) ≤
    physicalTrimmingRadius (Classes.length Gamma c) b}
  have hclosed : IsClosed S := isClosed_biUnion_finset fun c _hc =>
    isClosed_le (continuous_infDist_pt _) continuous_const
  have hsub : actualRemovedCollars Gamma F b ⊆ S := by
    intro q hq
    obtain ⟨c, hqc⟩ := mem_iUnion.mp hq
    obtain ⟨hc, hqc⟩ := mem_iUnion.mp hqc
    change infDist q (Classes.trace Gamma c) <
      physicalTrimmingRadius (Classes.length Gamma c) b at hqc
    exact mem_iUnion.mpr ⟨c, mem_iUnion.mpr ⟨hc, hqc.le⟩⟩
  have hclosedmem := closure_minimal hsub hclosed hp
  obtain ⟨c, hc⟩ := mem_iUnion.mp hclosedmem
  obtain ⟨hc, hdist⟩ := mem_iUnion.mp hc
  change infDist (OrbitSurface.projection Gamma x) (Classes.trace Gamma c) ≤
    physicalTrimmingRadius (Classes.length Gamma c) b at hdist
  obtain ⟨k, _hperiod, hcover⟩ := actual_near_cut_point_in_native_tube Gamma F hs hd z hz c hc
    b (hb c hc) hsmall x (interior_subset hx) (by linarith only [hdist])
  exact ⟨k, hcover⟩

theorem actual_native_tube_image_isOpen (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma)) (z : ℍ)
    (c : Classes.Primitive Gamma) (delta : Gamma) (R : ℝ) :
    IsOpen (OrbitSurface.projection (pieceGroup Gamma F z) ''
      ((actualCutLiftFermiChart Gamma c delta).symm '' {p : Plane | |p.1| < R})) := by
  rw [actual_child_lift_tube_image]
  exact isOpen_lt (continuous_infDist_pt _) continuous_const

end WP.V5.Stage1.FermiCollar
