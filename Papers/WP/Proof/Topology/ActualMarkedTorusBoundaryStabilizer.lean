import Papers.WP.Proof.Topology.ActualMarkedTorusBoundaryClass
import Papers.WP.Proof.Geometry.ActualPrimitiveWallStabilizer

/-! The actual marked boundary of an original compact torus component has
trivial integral class in the actual based matrix group. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set FundamentalGroup
open scoped UpperHalfPlane MatrixGroups
open LeanEval.Topology.ClassificationOfSurfaces

namespace WP.Geometry.HyperbolicModel.FiniteCut.PhysicalCuspLabels

open PrimitiveAxisBridge WP.Topology WP.Topology.CanonicalOrientableBoundary
open WP.V5.Local.RankTwo

open ConvexDomain Axial

/-- Every actual deck stabilizer of a geodesic boundary lift of the same
marked torus lies in the kernel of its integral abelianization. -/
theorem actual_torus_boundary_line_stabilizer_abelianization_one
    (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (F : Finset (Classes.Primitive Δ))
    (hs : ∀ c ∈ F, InjOn
      (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint
      (Classes.trace Δ c) (Classes.trace Δ d))
    (z : ℍ) (hz : z ∈ cutOpen Δ F) (hf : OrbitSurface.area Δ univ ≠ ⊤)
    (U : StandardOrientable.PairModel (finiteCutCompactCore Δ F z hz)
      (markedCoreBoundary Δ F hs hd z hz hf) 1 1)
    (hMark : H1Marking (pieceGroup Δ F z))
    (P : SL(2, ℝ)) (hP : range (conjugateAxis P) ⊆ frontier (pieceDomain Δ F z))
    (δ : pieceGroup Δ F z)
    (hδ : ∀ s, (δ : SL(2, ℝ)) • conjugateAxis P s ∈ range (conjugateAxis P)) :
    Abelianization.of δ = 1 := by
  let G := pieceGroup Δ F z
  let C := pieceDomain Δ F z
  let hI := pieceDomain_invariant Δ F z
  let hC := pieceDomain_closed Δ F z
  let w : frontier C := ⟨conjugateAxis P 0,hP (mem_range_self _)⟩
  let b := boundaryProjection G C hI hC w
  let k := ConnectedComponents.mk b
  let Q := physicalFrame Δ F hs hd z hz k
  have hB : b ∈ boundaryLineTrace G C hI hC Q := by
    change b ∈ boundaryLineTrace G C hI hC (physicalFrame Δ F hs hd z hz k)
    exact (Set.ext_iff.mp (physicalTrace_component Δ F hs hd z hz k) b).mpr rfl
  obtain ⟨w',hw',hb⟩ := hB
  have hp : OrbitSurface.projection G w = OrbitSurface.projection G w' :=
    congrArg (fun q : boundary G C => q.val.val) hb.symm
  obtain ⟨γ,hγ⟩ := (OrbitSurface.projection_eq_iff G _ _).mp hp
  let v := boundaryComponentLift Δ F hs hd z hz k
  have hQ : range (conjugateAxis Q) ⊆ frontier C := by
    change range (conjugateAxis (liftFrame Δ v.val.1.val v.val.2)) ⊆ frontier C
    rw [← axisLift_eq_normalized]
    exact v.property
  have hAct (s : ℝ) :
      conjugateAxis ((γ : SL(2, ℝ)) * P) s = (γ : SL(2, ℝ)) • conjugateAxis P s := by
    simp only [conjugateAxis,mul_smul]
  have hEq := boundaryLine_eq_of_meet C (pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz)
    ((γ : SL(2, ℝ)) * P) Q (smul_boundaryLine G C hI P hP γ) hQ
    ⟨w'.val,⟨0,(hAct 0).trans hγ⟩,hw'⟩
  let u := markedBoundaryPrimitiveAxis Δ F hs hd z hz k
  have hU : range u.axis = range (conjugateAxis Q) := by
    change range (cutLiftAxis Δ v.val.1.val v.val.2) =
      range (conjugateAxis (liftFrame Δ v.val.1.val v.val.2))
    rw [cutLiftAxis_range,axisLift_eq_normalized]
  let η := γ * δ * γ⁻¹
  have hη (t : ℝ) : (η : SL(2, ℝ)) • u.axis t ∈ range u.axis := by
    have ht : u.axis t ∈ range (conjugateAxis ((γ : SL(2, ℝ)) * P)) := by
      rw [hEq,← hU]
      exact mem_range_self t
    obtain ⟨s,hs⟩ := ht
    obtain ⟨r,hr⟩ := hδ s
    rw [hU,← hEq]
    refine ⟨r,?_⟩
    rw [hAct,hr,← hs,hAct]
    change _ = ((γ : SL(2, ℝ)) * δ * (γ : SL(2, ℝ))⁻¹) • _
    rw [mul_smul,mul_smul,inv_smul_smul]
  obtain ⟨n,hn⟩ := primitive_axis_stabilizer_eq_zpower G u η hη
  let i : markedIndex Δ F z := .inl k
  have hEnd := actual_marked_torus_boundary_abelianization_one Δ F hs hd z hz hf U hMark i
  have hη₀ : Abelianization.of η = 1 := by
    rw [hn,map_zpow]
    change Abelianization.of (markedEndDeck Δ F hs hd z hz i) ^ n = 1
    rw [hEnd,one_zpow]
  have hConj : Abelianization.of η = Abelianization.of δ := by
    simp only [η,map_mul,map_inv]
    rw [mul_comm (Abelianization.of γ) (Abelianization.of δ),mul_assoc,mul_inv_cancel,mul_one]
  exact hConj.symm.trans hη₀

end WP.Geometry.HyperbolicModel.FiniteCut.PhysicalCuspLabels
