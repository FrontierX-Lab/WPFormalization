import Papers.WP.Proof.Topology.ActualFiniteCutRankTwoMarking
import Papers.WP.Proof.Topology.ActualMarkedTorusBoundaryStabilizer

/-! A physical boundary stabilizer cannot occur in a generating pair
of the same actual one-ended torus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups
open LeanEval.Topology.ClassificationOfSurfaces

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge PhysicalCuspLabels Axial WP.Topology
open WP.Geometry.HyperbolicCusps ConvexDomain

/-- The genuine boundary matrix of the selected one-ended torus cannot be
one of two generators of the actual finite-cut component. -/
theorem actual_finite_cut_torus_not_two_generated_by_boundary
    (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (F : Finset (Classes.Primitive Δ))
    (z : ℍ) (hz : z ∈ cutOpen Δ F) (hf : OrbitSurface.area Δ univ ≠ ⊤)
    (hs : ∀ c ∈ F, InjOn
      (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint
      (Classes.trace Δ c) (Classes.trace Δ d))
    (hEuler : (OriginalBD.borderedGeometry Δ F z hz hf hs hd).negativeEuler = 1)
    (hGenus : (OriginalBD.borderedGeometry Δ F z hz hf hs hd).genus = 1)
    (P : SL(2, ℝ)) (hP : range (conjugateAxis P) ⊆ frontier (pieceDomain Δ F z))
    (δ γ : pieceGroup Δ F z)
    (hδ : ∀ s, (δ : SL(2, ℝ)) • conjugateAxis P s ∈ range (conjugateAxis P)) :
    Subgroup.closure ({δ,γ} : Set (pieceGroup Δ F z)) ≠ ⊤ := by
  intro hGen
  let Q := OriginalBD.borderedGeometry Δ F z hz hf hs hd
  obtain ⟨m,hm,_⟩ := actual_finite_cut_integral_h1_marking_of_two_generators Δ F z hz hf hs hd
    hEuler δ γ hGen
  obtain ⟨W,n,U,hW,_,hn,_,_⟩ := OriginalBD.borderedGeometry_genus_semantics Δ F z hz hf hs hd
  have hn' : n = Q.boundaries + Q.cusps := hn
  have he := Q.euler_eq
  change Q.negativeEuler = 1 at hEuler
  change Q.genus = 1 at hGenus
  have hOne : n = 1 := by omega
  change StandardOrientable.PairModel (finiteCutCompactCore Δ F z hz) W Q.genus n at U
  have U' : StandardOrientable.PairModel (finiteCutCompactCore Δ F z hz)
      (markedCoreBoundary Δ F hs hd z hz hf) 1 1 := by
    simpa only [hW,hGenus,hOne] using U
  have h₀ := actual_torus_boundary_line_stabilizer_abelianization_one Δ F hs hd z hz hf
    U' m P hP δ hδ
  rw [h₀,map_one,toAdd_one] at hm
  exact one_ne_zero (congrArg Prod.fst hm.symm)

end WP.Geometry.HyperbolicModel.FiniteCut
