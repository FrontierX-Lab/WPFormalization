import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanShorePositive

/-! An actual separating cut with exact positive cusp labels and axis order. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource

namespace Physical.Holonomy.Goldman.Periods

open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise

variable {g n : ℕ} {hr : 2 < 2 * g + n}
  {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : ClassicalFNCoordinates D L)
  {M : WPSource.GeometricMarkingGroup P}
  (C : BorderedWP.InversePrecompositionAction P L M)

local notation "d₀" => WP.dimension g n
local notation "V" => RealModel (WP.dimension g n)
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "Word" => Deck G.val
local notation "Raw" => BorderedWP.MarkedRepresentation P L
local notation "Idx" => Index (families hr)

variable {u : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P L}
  {x : RealModel (WP.dimension g n)} {j : Fin (WP.dimension g n)}
  {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P L}

local notation "Z₀" => BorderedWP.toMarkedClass ∘ u

open FreeGroup (of)
open SmoothCurves WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Leading.Fixed Leading.Fixed.Full

local notation "W₄" => Deck fourSurface.Source.val
local notation "P₄" => fourSurface.P
local notation "D₄" => actualWPPants 0 4 (by decide)
local notation "e₄" => horizontal 1
local notation "r₄" => SmoothCurves.rotation 1 (horizontal 1)

theorem ForwardEnd.peripheral {u : Word} (h : ForwardEnd P u) : Peripheral P u := by
  obtain ⟨i, h⟩ := h
  obtain ⟨d, hd⟩ := isConj_iff.mp h
  exact ⟨i, d, Or.inl hd.symm⟩

theorem ForwardEnd.positive {u : Word} (h : ForwardEnd P u)
    (B : ClassicalFNCoordinates D 0) (ρ : BorderedWP.MarkedRepresentation P 0)
    (hP : ∀ i, PositiveParabolicPSL (P.generator i : PSL2)) :
    PositiveParabolicPSL (ρ.val.hom u) := by
  obtain ⟨i, h⟩ := h
  obtain ⟨d, hd⟩ := isConj_iff.mp h
  exact (Filling.positive_orientation ρ B hP i).trans (isConj_iff.mpr
    ⟨ρ.val.hom d, by rw [← map_inv, ← map_mul, ← map_mul, hd]⟩)

theorem positive_polygon (hP : ∀ i, PositiveParabolicPSL (P.generator i : PSL2))
    (hs : IsSeparatingCut (D.sides j))
    (hl : cuffBoundary P (componentStabilizer (D.axis j) (D.sides j).left) (D.axis j).deck)
    (hr' : cuffBoundary P (componentStabilizer (D.axis j) (D.sides j).right) (D.axis j).deck) :
    ∃ (a b c d : Word) (R : Cut D j), ends R = [a, b, c, d] ∧
      a * b = (D.axis j).deck ∧ c * d = (D.axis j).deck⁻¹ ∧
      ∀ u ∈ ends R, ForwardEnd P u := by
  obtain ⟨a, b, ha, hb, h₁, h₂, he⟩ := hl
  obtain ⟨c, d, hc, hd, h₃, h₄, hf⟩ := reverse_boundary hr'
  let k := (D.axis j).deck
  let H := componentStabilizer (D.axis j) (D.sides j).left
  let K := componentStabilizer (D.axis j) (D.sides j).right
  have hk : k ∈ H := (D.sides j).edgeLeft (seamWord (D.sides j)).property
  have ht : k ∈ K := (D.sides j).edgeRight (seamWord (D.sides j)).property
  have hp : d⁻¹ * c⁻¹ = k := by rw [← mul_inv_rev, hf, inv_inv]
  have hq : a * b = k := he
  let R : Separating D j := ⟨hs,
    ⟨[a, b], [a, b, k⁻¹], [], by simp [← mul_assoc, hq],
      by simpa using And.intro ha (And.intro hb (H.inv_mem hk)), List.Perm.refl _⟩,
    ⟨[c, d], [c, d, k], [], by simp [← mul_assoc, hf, k],
      by simpa using And.intro hc (And.intro hd ht), List.Perm.refl _⟩⟩
  refine ⟨a, b, c, d, .inl R, rfl, he, hf, ?_⟩
  intro u hu
  change u ∈ [a, b, c, d] at hu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl
  · apply positive_on_left (D.sides j) hP ha h₁
    simpa [← he] using peripheral_cusp h₂
  · apply positive_on_left (D.sides j) hP hb h₂
    rw [← he]
    exact other_factor h₁
  · apply positive_on_right (D.sides j) hP hc h₃
    change IsParabolicPSL (_ * (k : PSL2))
    rw [← hp]
    exact other_factor (peripheral_inverse h₄)
  apply positive_on_right (D.sides j) hP hd h₄
  change IsParabolicPSL (_ * (k : PSL2))
  rw [← hp]
  simpa using peripheral_cusp (peripheral_inverse h₃)

local instance : NeZero (pantsDimension fourSurface.g fourSurface.n) := ⟨by decide⟩

theorem four_positive_ends :
    ∃ (a b c d : W₄) (R : Cut (D₄) (0 : Fin 1)), ends R = [a, b, c, d] ∧
      a * b = ((D₄).axis 0).deck ∧ c * d = ((D₄).axis 0).deck⁻¹ ∧
      ∀ u ∈ ends R, ForwardEnd (P₄) u := by
  let E : Full fourSurface := ⟨D₄⟩
  let s := E.P.sides 0
  have hs := original_four_cusp_reference_separating_presentation E.P 0
  have he : (E.axis 0).deck ∈ wallStabilizer (E.axis 0) := (seamWord s).property
  obtain ⟨B, hb, hx, hy⟩ := four_waist E s.left (s.edgeLeft he)
  obtain ⟨T, ht, hw, hz⟩ := four_waist E s.right (s.edgeRight he)
  exact positive_polygon (actualWPPeripheral_positive 0 4 (by decide)) hs.1
    (trinion_boundary B hb hx hy) (trinion_boundary T ht hw hz)

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
