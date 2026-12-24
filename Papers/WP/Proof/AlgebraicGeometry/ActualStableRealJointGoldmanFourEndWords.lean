import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanCriticalSurface

/-! The oriented four-word boundary of the actual separating cuff. -/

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

private theorem threeSidedCap {H : Subgroup Word} {a b k : Word}
    (ha : a ∈ H) (hb : b ∈ H) (he : a * b * k = 1)
    (pos neg : List Word) (hp : pos ++ neg.map Inv.inv = [k]) :
    ∃ T : Goldman.Polygon H pos neg, T.ends = [a, b] := by
  have hk : k ∈ H := by
    rw [show k = (a * b)⁻¹ from eq_inv_of_mul_eq_one_right he]
    exact H.inv_mem (H.mul_mem ha hb)
  refine ⟨⟨[a, b], [a, b, k], [], ?_, ?_, ?_⟩, rfl⟩
  · simpa only [List.prod_cons, List.prod_nil, mul_one, ← mul_assoc] using he
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ha
    · exact hb
    exact hk
  simp only [List.append_nil, List.append_assoc, hp]
  exact List.Perm.refl _

theorem oriented_ends (hs : IsSeparatingCut (D.sides j))
    (hl : cuffBoundary P (componentStabilizer (D.axis j) (D.sides j).left) (D.axis j).deck)
    (hr' : cuffBoundary P (componentStabilizer (D.axis j) (D.sides j).right) (D.axis j).deck) :
    ∃ (a b c d : Word) (R : Cut D j), ends R = [a, b, c, d] ∧
      a * b = (D.axis j).deck ∧ c * d = (D.axis j).deck⁻¹ ∧
      ∀ u ∈ ends R, Peripheral P u := by
  obtain ⟨a, b, ha, hb, h₁, h₂, he⟩ := hl
  obtain ⟨c, d, hc, hd, h₃, h₄, hf⟩ := reverse_boundary hr'
  obtain ⟨l, hl⟩ := threeSidedCap ha hb (show a * b * (D.axis j).deck⁻¹ = 1 by
    rw [he, mul_inv_cancel]) [] [(D.axis j).deck] rfl
  obtain ⟨r, hr⟩ := threeSidedCap hc hd (show c * d * (D.axis j).deck = 1 by
    rw [hf, inv_mul_cancel]) [(D.axis j).deck] [] rfl
  refine ⟨a, b, c, d, .inl ⟨hs, l, r⟩, ?_, he, hf, ?_⟩
  · simp [ends, hl, hr]
  intro u hu
  simp only [ends, hl, hr, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with (rfl | rfl) | (rfl | rfl)
  · exact h₁
  · exact h₂
  · exact h₃
  exact h₄

local instance : NeZero (pantsDimension fourSurface.g fourSurface.n) := ⟨by decide⟩

theorem four_end_words :
    ∃ (a b c d : W₄) (R : Cut (D₄) (0 : Fin 1)), ends R = [a, b, c, d] ∧
      a * b = ((D₄).axis 0).deck ∧ c * d = ((D₄).axis 0).deck⁻¹ ∧
      ∀ u ∈ ends R, Peripheral (P₄) u := by
  let E : Full fourSurface := ⟨D₄⟩
  let s := E.P.sides 0
  have hs := original_four_cusp_reference_separating_presentation E.P 0
  have he : (E.axis 0).deck ∈ wallStabilizer (E.axis 0) := (seamWord s).property
  obtain ⟨B, hb, hx, hy⟩ := four_waist E s.left (s.edgeLeft he)
  obtain ⟨T, ht, hw, hz⟩ := four_waist E s.right (s.edgeRight he)
  exact oriented_ends hs.1 (trinion_boundary B hb hx hy) (trinion_boundary T ht hw hz)

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
