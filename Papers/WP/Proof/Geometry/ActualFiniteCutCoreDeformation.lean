import Papers.WP.Proof.Geometry.ActualFiniteCutCuspDeformation

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric _root_.Topology unitInterval

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain WP.Geometry.HyperbolicCusps
open WP.Topology.FiniteSupportedDeformations

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)
variable (hf : OrbitSurface.area Δ univ ≠ ⊤)

/-- Enumerate precisely the proved finite actual intrinsic cusp classes. -/
def finiteCutCuspEnumeration : List (ParabolicCuspClass (pieceGroup Δ F z)) := by
  classical
  letI := finite_finiteCutCuspClasses Δ F z hz hf
  letI := Fintype.ofFinite (ParabolicCuspClass (pieceGroup Δ F z))
  exact Finset.univ.toList

@[simp] theorem mem_finiteCutCuspEnumeration (c : ParabolicCuspClass (pieceGroup Δ F z)) :
    c ∈ finiteCutCuspEnumeration Δ F z hz hf := by
  classical
  unfold finiteCutCuspEnumeration
  simp

/-- A finite composition of original supported deformations on the same closed piece. -/
def finiteCutCoreDeformation :
    C(I × Space (pieceGroup Δ F z) (pieceDomain Δ F z),
      Space (pieceGroup Δ F z) (pieceDomain Δ F z)) :=
  compose (finiteCutCuspDeformation Δ F z hz) (finiteCutCuspEnumeration Δ F z hz hf)

theorem finiteCutCoreDeformation_zero
    (p : Space (pieceGroup Δ F z) (pieceDomain Δ F z)) :
    finiteCutCoreDeformation Δ F z hz hf (0, p) = p :=
  compose_zero _ (finiteCutCuspDeformation_zero Δ F z hz) _ p

theorem finiteCutCoreDeformation_fixed (t : I)
    (p : Space (pieceGroup Δ F z) (pieceDomain Δ F z))
    (hp : p ∈ finiteCutCompactCore Δ F z hz) :
    finiteCutCoreDeformation Δ F z hz hf (t, p) = p := by
  apply compose_fixed _
    (fun c => Subtype.val ⁻¹' cuspClassRegionAt (pieceGroup Δ F z)
      (finiteCutCoreDepth Δ F z hz) c)
    (finiteCutCuspDeformation_fixed Δ F z hz)
  intro c _ hc
  have hnot : p ∈ (finiteCutCompactCore Δ F z hz)ᶜ := by
    rw [finiteCutCompactCore_cusp_complement]
    exact mem_iUnion.mpr ⟨c, hc⟩
  exact hnot hp

/-- The endpoint avoids every true intrinsic cusp and therefore lies in the original K. -/
theorem finiteCutCoreDeformation_one_mem
    (p : Space (pieceGroup Δ F z) (pieceDomain Δ F z)) :
    finiteCutCoreDeformation Δ F z hz hf (1, p) ∈ finiteCutCompactCore Δ F z hz := by
  by_contra hp
  have hc : finiteCutCoreDeformation Δ F z hz hf (1, p) ∈
      (finiteCutCompactCore Δ F z hz)ᶜ := hp
  rw [finiteCutCompactCore_cusp_complement] at hc
  obtain ⟨c, hc⟩ := mem_iUnion.mp hc
  have hn := compose_one_avoids (finiteCutCuspDeformation Δ F z hz)
    (fun d => Subtype.val ⁻¹' cuspClassRegionAt (pieceGroup Δ F z)
      (finiteCutCoreDepth Δ F z hz) d)
    (finiteCutCuspDeformation_one_notMem Δ F z hz)
    (finiteCutCuspDeformation_preserves_other Δ F z hz)
    (finiteCutCuspEnumeration Δ F z hz hf) c (mem_finiteCutCuspEnumeration Δ F z hz hf c) p
  exact hn hc

end WP.Geometry.HyperbolicModel.FiniteCut
