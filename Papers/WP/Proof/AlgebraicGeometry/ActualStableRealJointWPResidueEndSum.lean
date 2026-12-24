import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanPositivePolygon

/-! The four positive peripheral classes occur with multiplicity one. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

variable {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : BorderedWP.ClassicalFNCoordinates D L)


variable {M : WPSource.GeometricMarkingGroup P}
  {C : BorderedWP.InversePrecompositionAction P L M}

open SmoothCurves WPSource
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal

open scoped MatrixGroups
open WP.V5.Local.BasedCarrier WP.V5.Local.BorderedWP.TraceCoordinates
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.V5.Stage1.MarkedPantsFamilyProposal WP.V5.Task2.CriticalMoving
open WP.V5.Spectral.ParabolicPairProof

namespace Holonomy
local notation "axialDiagonal" => WP.Geometry.HyperbolicModel.Axial.diagonal
local notation "SL₂" => SL(2, ℝ)
local notation "Raw" => BorderedWP.MarkedRepresentation P L
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "L₀" => (Fin (pantsDimension g n) → ℝ)

namespace Goldman
namespace Periods
open scoped Matrix.Norms.Elementwise



local notation "Word" => Deck G.val
local notation "Co" => (Deck G.val → Mat)



variable {ρ : BorderedWP.MarkedRepresentation P L} {U W : Deck G.val → Mat}
    {a : Deck G.val} {X Y : Mat} {z : Deck G.val → ℝ}
theorem end_sum {P : PeripheralSystem G.val 4}
    (hχ : ∀ t j : Fin 4, ∃ χ : Word → ℝ, (∀ b c, χ (b * c) = χ b + χ c) ∧
      ∀ k, χ (P.generator k) = (if t = k then 1 else 0) - (if j = k then 1 else 0))
    {a b c d : Word} (hm : a * b * (c * d) = 1)
    (hp : ∀ u ∈ [a,b,c,d], ForwardEnd P u) (r : ConjClasses (Deck G.val) → ℝ) :
    ([a,b,c,d].map fun u => r (ConjClasses.mk u)).sum =
      ∑ t, r (ConjClasses.mk (P.generator t)) := by
  obtain ⟨i, hi⟩ := hp a (by simp)
  obtain ⟨j, hj⟩ := hp b (by simp)
  obtain ⟨k, hk⟩ := hp c (by simp)
  obtain ⟨l, hl⟩ := hp d (by simp)
  let p : Fin 4 → Fin 4 := ![i,j,k,l]
  have hs : Function.Surjective p := by
    intro t
    by_contra hn
    have ht (m : Fin 4) : t ≠ p m := fun h => hn ⟨m,h.symm⟩
    obtain ⟨χ,ha,he⟩ := hχ t i
    have eq {u v : Word} (h : IsConj u v) : χ v = χ u := by
      obtain ⟨w,rfl⟩ := isConj_iff.mp h
      have h₀ := ha w w⁻¹
      rw [mul_inv_cancel] at h₀
      have h₁ := ha 1 1
      rw [one_mul] at h₁
      rw [ha,ha]
      linarith
    have h₁ := ha 1 1
    rw [one_mul] at h₁
    have h := congrArg χ hm
    rw [ha,ha,ha,eq hi,eq hj,eq hk,eq hl,he,he,he,he,
      ite_eq_right (show t ≠ i from ht 0), ite_eq_right (show t ≠ j from ht 1),
      ite_eq_right (show t ≠ k from ht 2), ite_eq_right (show t ≠ l from ht 3),
      ite_eq_left rfl] at h
    split_ifs at h <;> linarith
  let e := Equiv.ofBijective p ⟨Finite.injective_iff_surjective.mpr hs, hs⟩
  rw [← Equiv.sum_comp e (fun t => r (ConjClasses.mk (P.generator t))), Fin.sum_univ_four]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    ← ConjClasses.mk_eq_mk_iff_isConj.mpr hi, ← ConjClasses.mk_eq_mk_iff_isConj.mpr hj,
    ← ConjClasses.mk_eq_mk_iff_isConj.mpr hk, ← ConjClasses.mk_eq_mk_iff_isConj.mpr hl,
    add_assoc]
  rfl

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
