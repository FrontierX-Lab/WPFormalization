import Papers.WP.Proof.Topology.ActualFiniteCutRankTwoMarking
import Papers.WP.Proof.Topology.ActualMarkedTorusBoundaryClass

/-! The original primitive cusp of a punctured torus has trivial integral
class in the original matrix deck group. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups
open LeanEval.Topology.ClassificationOfSurfaces

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge PhysicalCuspLabels WP.Topology WP.Geometry.HyperbolicCusps

/-- A primitive parabolic cannot be one of two generators of an actual
one-ended torus component. The marked cusp is the original peripheral. -/
theorem actual_finite_cut_torus_not_two_generated_by_cusp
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
    (δ γ : pieceGroup Δ F z) (hδ : δ ∈ primitiveParabolics (pieceGroup Δ F z)) :
    Subgroup.closure ({δ,γ} : Set (pieceGroup Δ F z)) ≠ ⊤ := by
  intro hGen
  let Q := OriginalBD.borderedGeometry Δ F z hz hf hs hd
  let G := pieceGroup Δ F z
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
  let c : ParabolicCuspClass G := Quotient.mk _ ⟨δ,hδ⟩
  have hEnd := actual_marked_torus_boundary_abelianization_one Δ F hs hd z hz hf
    U' m (.inr c)
  change Abelianization.of (cuspClassPrimitive G c).val = 1 at hEnd
  have hOut : Quotient.mk (parabolicCuspSetoid G) (cuspClassPrimitive G c) = c :=
    Quotient.out_eq c
  obtain ⟨b,hb | hb⟩ := (parabolicCuspClass_eq_iff G (cuspClassPrimitive G c) ⟨δ,hδ⟩).mp hOut
  · have h₀ : Abelianization.of δ = 1 := by
      change δ = b * (cuspClassPrimitive G c).val * b⁻¹ at hb
      rw [hb,map_mul,map_mul,map_inv,hEnd,mul_one,mul_inv_cancel]
    rw [h₀,map_one,toAdd_one] at hm
    exact one_ne_zero (congrArg Prod.fst hm.symm)
  · have h₀ : Abelianization.of δ = 1 := by
      change δ = b * (cuspClassPrimitive G c).val⁻¹ * b⁻¹ at hb
      rw [hb,map_mul,map_mul,map_inv,map_inv,hEnd,inv_one,mul_one,mul_inv_cancel]
    rw [h₀,map_one,toAdd_one] at hm
    exact one_ne_zero (congrArg Prod.fst hm.symm)

end WP.Geometry.HyperbolicModel.FiniteCut
