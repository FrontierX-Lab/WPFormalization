import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanFreeTriple

/-! Construct the four-puncture oriented Goldman polygon and its actual free deck basis. -/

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
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Leading.Fixed Leading.Fixed.Full

theorem separating_cut (hs : IsSeparatingCut (D.sides j))
    (hl : cuffBoundary P (componentStabilizer (D.axis j) (D.sides j).left) (D.axis j).deck)
    (hr' : cuffBoundary P (componentStabilizer (D.axis j) (D.sides j).right) (D.axis j).deck) :
    ∃ R : Cut D j, ∀ b ∈ ends R, Peripheral P b := by
  obtain ⟨p, q, hp, hq, h₁, h₂, he⟩ := hl
  obtain ⟨s, t, hs', ht, h₃, h₄, hf⟩ := reverse_boundary hr'
  let a := (D.axis j).deck
  let H := componentStabilizer (D.axis j) (D.sides j).left
  let K := componentStabilizer (D.axis j) (D.sides j).right
  have ha : a ∈ H := (D.sides j).edgeLeft (seamWord (D.sides j)).property
  have hb : a ∈ K := (D.sides j).edgeRight (seamWord (D.sides j)).property
  let l : Goldman.Polygon H [] [a] :=
    { ends := [p, q]
      sides := [p, q, a⁻¹]
      pairs := []
      relator := by
        simp only [List.prod_cons, List.prod_nil, mul_one, ← mul_assoc, he]
        exact mul_inv_cancel a
      inside := by
        intro b h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl
        · exact hp
        · exact hq
        exact H.inv_mem ha
      matching := List.Perm.refl _ }
  let r : Goldman.Polygon K [a] [] :=
    { ends := [s, t]
      sides := [s, t, a]
      pairs := []
      relator := by
        simp only [List.prod_cons, List.prod_nil, mul_one, ← mul_assoc, hf]
        exact inv_mul_cancel a
      inside := by
        intro b h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl
        · exact hs'
        · exact ht
        exact hb
      matching := List.Perm.refl _ }
  refine ⟨.inl ⟨hs, l, r⟩, ?_⟩
  intro b h
  change b ∈ [p, q, s, t] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact h₁
  · exact h₂
  · exact h₃
  exact h₄

local instance : NeZero (pantsDimension fourSurface.g fourSurface.n) := ⟨by decide⟩

theorem four_deck (E : Full fourSurface) :
    Nonempty (FreeGroup (Fin 3) ≃* Deck fourSurface.Source.val) ∧
      ∃ R : Cut E.P (0 : Fin 1), ∀ b ∈ ends R, Peripheral fourSurface.P b := by
  let s := E.P.sides 0
  have hs := original_four_cusp_reference_separating_presentation E.P 0
  have he : (E.axis 0).deck ∈ wallStabilizer (E.axis 0) := (seamWord s).property
  obtain ⟨B, hb, hx, hy⟩ := four_waist E s.left (s.edgeLeft he)
  obtain ⟨T, ht, hw, hz⟩ := four_waist E s.right (s.edgeRight he)
  constructor
  · exact free_triple (E.axis 0).deck (B (of true)).val (T (of true)).val
      (fun _ _ => split_generators s hs B T hb ht)
  exact separating_cut hs.1 (trinion_boundary B hb hx hy) (trinion_boundary T ht hw hz)

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
