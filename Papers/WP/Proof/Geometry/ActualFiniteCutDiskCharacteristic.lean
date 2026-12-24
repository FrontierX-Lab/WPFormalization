import Papers.WP.Proof.Geometry.CompactKleinJordanDisk

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric _root_.Topology
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicDirichlet
open WP.Geometry.HyperbolicDirichlet.CoreMatching WP.Geometry.HyperbolicCusps

namespace WP.Geometry.HyperbolicModel.FiniteCut
open PrimitiveAxisBridge

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)
variable (hf : OrbitSurface.area Δ univ ≠ ⊤)
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
variable (δ : ℝ) (hδ : 0 < δ) (hδe : δ ≤ finiteCutCoreDepth Δ F z hz)
variable (p : closedBall (0 : ℂ) 1 ≃ₜ relativeFiniteCutTruncatedDomain Δ F z hz hf δ)

/-- The actual disk characteristic lands in the ORIGINAL Ke via the original DepthPair.symm. -/
def relativeDiskToOriginalCore : C(closedBall (0 : ℂ) 1, finiteCutCompactCore Δ F z hz) where
  toFun x := relativeTruncatedToOriginalCore Δ F z hz hf hs hd δ hδ hδe (p x)
  continuous_toFun :=
    (relativeTruncatedToOriginalCore Δ F z hz hf hs hd δ hδ hδe).continuous.comp p.continuous

@[simp] theorem relativeDiskToOriginalCore_coe (x : closedBall (0 : ℂ) 1) :
    (relativeDiskToOriginalCore Δ F z hz hf hs hd δ hδ hδe p x).val.val =
      (finiteCutDepthAmbientHomeomorph Δ F z hz hf δ hδ hδe).symm
        (OrbitSurface.projection (pieceGroup Δ F z) (p x).val) := rfl

/-- The characteristic is onto the original core, not onto a newly chosen target. -/
theorem relativeDiskToOriginalCore_surjective :
    Function.Surjective (relativeDiskToOriginalCore Δ F z hz hf hs hd δ hδ hδe p) :=
  (relativeTruncatedToOriginalCore_surjective Δ F z hz hf hs hd δ hδ hδe).comp p.surjective

/-- Composition with the real disk homeomorphism preserves the proved quotient topology. -/
theorem relativeDiskToOriginalCore_quotient :
    IsQuotientMap (relativeDiskToOriginalCore Δ F z hz hf hs hd δ hδ hδe p) := by
  exact (relativeTruncatedToOriginalCore_quotient Δ F z hz hf hs hd δ hδ hδe).comp
    p.isQuotientMap

/-- Its complete fibers are exactly the original subgroup orbits of the upstairs disk points. -/
theorem relativeDiskToOriginalCore_fiber (x y : closedBall (0 : ℂ) 1) :
    relativeDiskToOriginalCore Δ F z hz hf hs hd δ hδ hδe p x =
      relativeDiskToOriginalCore Δ F z hz hf hs hd δ hδ hδe p y ↔
        ∃ a : pieceGroup Δ F z, a • (p x).val = (p y).val :=
  relativeTruncatedToOriginalCore_fiber Δ F z hz hf hs hd δ hδ hδe (p x) (p y)

/-- Interior disk points have no identifications even against the whole closed disk.
This uses original Dirichlet uniqueness, not an assumed characteristic-map property. -/
theorem relativeDiskToOriginalCore_interior_fiber
    (hpI : ∀ x : closedBall (0 : ℂ) 1, (p x).val ∈ interior
      (relativeFiniteCutTruncatedDomain Δ F z hz hf δ) ↔ x.val ∈ ball 0 1)
    (x y : closedBall (0 : ℂ) 1) (hx : x.val ∈ ball 0 1)
    (he : relativeDiskToOriginalCore Δ F z hz hf hs hd δ hδ hδe p x =
      relativeDiskToOriginalCore Δ F z hz hf hs hd δ hδ hδe p y) : x = y := by
  apply p.injective
  apply Subtype.ext
  apply interior_dirichlet_projection_fiber (pieceGroup Δ F z)
    (finiteCutInteriorCoreCenter Δ F z hz hf) (p x).val (p y).val
  · exact interior_mono (show relativeFiniteCutTruncatedDomain Δ F z hz hf δ ⊆
      dirichletCell (pieceGroup Δ F z) (finiteCutInteriorCoreCenter Δ F z hz hf) from
        fun _ hw => hw.1.1) ((hpI x).mpr hx)
  · exact (p y).property.1.1
  · exact (OrbitSurface.projection_eq_iff _ _ _).mpr
      ((relativeDiskToOriginalCore_fiber Δ F z hz hf hs hd δ hδ hδe p x y).mp he)

/-- Physical boundary points remain fixed under transport back to the original depth e. -/
theorem relativeDiskToOriginalCore_physical (x : closedBall (0 : ℂ) 1)
    (hx : (p x).val ∈ frontier (pieceDomain Δ F z)) :
    (relativeDiskToOriginalCore Δ F z hz hf hs hd δ hδ hδe p x).val.val =
      OrbitSurface.projection (pieceGroup Δ F z) (p x).val :=
  relativeTruncatedToOriginalCore_physical Δ F z hz hf hs hd δ hδ hδe (p x) hx

/-- Every canonical cusp circle has a disk lift with the exact same original-e triangle. -/
theorem relativeDiskToOriginalCore_horocycle_lifts
    (c : ParabolicCuspClass (pieceGroup Δ F z))
    (u : AddCircle (cuspClassShift (pieceGroup Δ F z) c)) :
    ∃ x : closedBall (0 : ℂ) 1,
      (relativeTruncatedCoreProjection Δ F z hz hf hs hd δ (p x)).val =
        finiteCutDepthHorocycle Δ F z hz hf hs hd δ hδ hδe c u ∧
      (relativeDiskToOriginalCore Δ F z hz hf hs hd δ hδ hδe p x).val =
        finiteCutDepthHorocycle Δ F z hz hf hs hd (finiteCutCoreDepth Δ F z hz)
          (finiteCutCoreDepth_pos Δ F z hz) le_rfl c u := by
  obtain ⟨y, hy, he⟩ := relativeTruncatedToOriginalCore_horocycle_lifts
    Δ F z hz hf hs hd δ hδ hδe c u
  obtain ⟨x, rfl⟩ := p.surjective y
  exact ⟨x, hy, he⟩

end WP.Geometry.HyperbolicModel.FiniteCut
