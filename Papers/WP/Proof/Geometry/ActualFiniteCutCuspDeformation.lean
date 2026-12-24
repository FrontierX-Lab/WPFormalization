import Papers.WP.Proof.Geometry.ActualFiniteCutCompactCore
import Papers.WP.Proof.Topology.FiniteSupportedDeformations

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric _root_.Topology unitInterval

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain WP.Geometry.HyperbolicCusps

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The original deformation preserves every set containing its real closed support. -/
theorem cuspDeformation_preserves_set (e : ℝ) (he : 0 < e) (heq : e < 1 / 4)
    (c : ParabolicCuspClass Γ) (S : Set (OrbitSurface Γ))
    (hS : closure (cuspClassRegionAt Γ e c) ⊆ S) (t : I) (p : OrbitSurface Γ)
    (hp : p ∈ S) : cuspClassDeformation Γ e he heq c (t, p) ∈ S := by
  have hdisj : Disjoint (closure (cuspRegion Γ e (cuspClassPrimitive Γ c).val)) Sᶜ := by
    rw [← cuspClassRegionAt_representative]
    exact disjoint_left.mpr (fun _ hx hy => hy (hS hx))
  exact not_not.mp (singleCuspDeformation_preserves_complement Γ
    (cuspClassPrimitive Γ c).val (cuspClassPrimitive Γ c).property
    (cuspClassFrame Γ c) (cuspClassShift Γ c) (cuspClassFrame_form Γ c)
    (cuspClassShift_ne_zero Γ c) e he heq t p Sᶜ hdisj (not_not.mpr hp))

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)

/-- The whole original support at the exact core depth lies inside the original piece. -/
theorem finiteCut_core_cusp_support (c : ParabolicCuspClass (pieceGroup Δ F z)) :
    closure (cuspClassRegionAt (pieceGroup Δ F z) (finiteCutCoreDepth Δ F z hz) c) ⊆
      imageDomain (pieceGroup Δ F z) (pieceDomain Δ F z) := by
  have hreg : cuspClassRegionAt (pieceGroup Δ F z) (finiteCutCoreDepth Δ F z hz) c ⊆
      cuspClassRegionAt (pieceGroup Δ F z) (finiteCutCuspDepth Δ F z hz / 2) c := by
    rw [cuspClassRegionAt_representative, cuspClassRegionAt_representative]
    rintro p ⟨x, hx, rfl⟩
    refine ⟨x, ?_, rfl⟩
    change dist x (((cuspClassPrimitive (pieceGroup Δ F z) c).val : SL(2, ℝ)) • x) <
      2 * (finiteCutCuspDepth Δ F z hz / 2)
    change dist x (((cuspClassPrimitive (pieceGroup Δ F z) c).val : SL(2, ℝ)) • x) <
      2 * finiteCutCoreDepth Δ F z hz at hx
    linarith [finiteCutCoreDepth_le_tail Δ F z hz]
  intro p hp
  obtain ⟨x, hx, rfl⟩ := finiteCut_closed_cusp_inside Δ F z hz c (closure_mono hreg hp)
  exact ⟨x, subset_closure hx, rfl⟩

/-- Restrict the unchanged actual cusp deformation to the same closed intrinsic piece. -/
def finiteCutCuspDeformation (c : ParabolicCuspClass (pieceGroup Δ F z)) :
    C(I × Space (pieceGroup Δ F z) (pieceDomain Δ F z),
      Space (pieceGroup Δ F z) (pieceDomain Δ F z)) where
  toFun p := ⟨cuspClassDeformation (pieceGroup Δ F z) (finiteCutCoreDepth Δ F z hz)
    (finiteCutCoreDepth_pos Δ F z hz) (finiteCutCoreDepth_lt_quarter Δ F z hz) c (p.1, p.2.val),
    cuspDeformation_preserves_set _ _ _ _ c _ (finiteCut_core_cusp_support Δ F z hz c)
      p.1 p.2.val p.2.property⟩
  continuous_toFun := ((cuspClassDeformation (pieceGroup Δ F z)
    (finiteCutCoreDepth Δ F z hz) (finiteCutCoreDepth_pos Δ F z hz)
    (finiteCutCoreDepth_lt_quarter Δ F z hz) c).continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _

@[simp] theorem finiteCutCuspDeformation_coe
    (c : ParabolicCuspClass (pieceGroup Δ F z)) (t : I)
    (p : Space (pieceGroup Δ F z) (pieceDomain Δ F z)) :
    (finiteCutCuspDeformation Δ F z hz c (t, p)).val =
      cuspClassDeformation (pieceGroup Δ F z) (finiteCutCoreDepth Δ F z hz)
        (finiteCutCoreDepth_pos Δ F z hz) (finiteCutCoreDepth_lt_quarter Δ F z hz) c (t, p.val) :=
  rfl

theorem finiteCutCuspDeformation_zero (c : ParabolicCuspClass (pieceGroup Δ F z))
    (p : Space (pieceGroup Δ F z) (pieceDomain Δ F z)) :
    finiteCutCuspDeformation Δ F z hz c (0, p) = p := by
  apply Subtype.ext
  exact cuspClassDeformation_zero _ _ _ _ _ _

theorem finiteCutCuspDeformation_fixed (c : ParabolicCuspClass (pieceGroup Δ F z))
    (t : I) (p : Space (pieceGroup Δ F z) (pieceDomain Δ F z))
    (hp : p.val ∉ cuspClassRegionAt (pieceGroup Δ F z) (finiteCutCoreDepth Δ F z hz) c) :
    finiteCutCuspDeformation Δ F z hz c (t, p) = p := by
  apply Subtype.ext
  exact cuspClassDeformation_fixed _ _ _ _ _ _ _ hp

theorem finiteCutCuspDeformation_one_notMem (c : ParabolicCuspClass (pieceGroup Δ F z))
    (p : Space (pieceGroup Δ F z) (pieceDomain Δ F z)) :
    (finiteCutCuspDeformation Δ F z hz c (1, p)).val ∉
      cuspClassRegionAt (pieceGroup Δ F z) (finiteCutCoreDepth Δ F z hz) c :=
  cuspClassDeformation_one_notMem _ _ _ _ _ _

theorem finiteCutCuspDeformation_preserves_other
    (c d : ParabolicCuspClass (pieceGroup Δ F z)) (hcd : c ≠ d)
    (t : I) (p : Space (pieceGroup Δ F z) (pieceDomain Δ F z))
    (hp : p.val ∉ cuspClassRegionAt (pieceGroup Δ F z) (finiteCutCoreDepth Δ F z hz) d) :
    (finiteCutCuspDeformation Δ F z hz c (t, p)).val ∉
      cuspClassRegionAt (pieceGroup Δ F z) (finiteCutCoreDepth Δ F z hz) d :=
  cuspClassDeformation_preserves_other _ _ _ _ _ _ hcd _ _ hp

end WP.Geometry.HyperbolicModel.FiniteCut
