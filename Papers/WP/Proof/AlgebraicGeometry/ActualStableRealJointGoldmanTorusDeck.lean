import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanTorusHNN

/-! The actual torus has an oriented Goldman loop and a free deck of rank two. -/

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

open scoped Pointwise UpperHalfPlane
open Leading.Fixed Leading.Fixed.Full

variable {a : PSLAxis G.val} (S : CutSides a)
local notation "U" => componentRegion a S.left
local notation "W" => componentRegion a S.right
local notation "H" => componentStabilizer a S.left

theorem single_loop (N : NonseparatingSides (D.sides j))
    (h : adaptedLoop P (D.sides j) N) :
    ∃ R : Cut D j, ∀ b ∈ ends R, Peripheral P b := by
  let k := D.axis j
  let t := D.sides j
  let L₁ := componentStabilizer k t.left
  let y := returnEdge k.deck N.stableLetter
  let x := k.deck * y⁻¹
  have ha : k.deck ∈ L₁ := t.edgeLeft (seamWord t).property
  have hy : y ∈ L₁ := N.conjugateEdgeLeft (seamWord t)
  have hx : x ∈ L₁ := L₁.mul_mem ha (L₁.inv_mem hy)
  have hp : Peripheral P x := by
    have hh := peripheral_conj (peripheral_inverse h.2) k.deck
    change Peripheral P (k.deck * (k.deck⁻¹ * y)⁻¹ * k.deck⁻¹) at hh
    rwa [show k.deck * (k.deck⁻¹ * y)⁻¹ * k.deck⁻¹ = x by unfold x; group] at hh
  let b : Goldman.Polygon L₁ [y] [k.deck] :=
    { ends := [x]
      sides := [x, y, k.deck⁻¹]
      pairs := []
      relator := by
        simp only [List.prod_cons, List.prod_nil, mul_one, x]
        group
      inside := by
        intro u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl
        · exact hx
        · exact hy
        exact L₁.inv_mem ha
      matching := List.Perm.refl _ }
  refine ⟨.inr ⟨N, b⟩, ?_⟩
  intro u hu
  change u ∈ [x] at hu
  rw [List.mem_singleton.mp hu]
  exact hp

theorem torus_deck (E : Full puncturedTorus) :
    Nonempty (FreeGroup Bool ≃* Deck puncturedTorus.Source.val) ∧
      ∃ R : Cut E.P (0 : Fin 1), ∀ b ∈ ends R, Peripheral puncturedTorus.P b := by
  obtain ⟨N, hN⟩ := torus_letter E
  refine ⟨?_, single_loop N hN⟩
  rcases E.P.presentation (0 : Fin 1) with h | ⟨T, ht⟩
  · exact (h.1 N.stableLetter N.sideImage).elim
  exact deck_of_pair (hnn_free _ N (change_letter _ N T ht) hN.1)

theorem torus_cuff_invariant {L : Fin 1 → ℝ} {E : puncturedTorus.Decomposition}
    (F : ClassicalFNCoordinates E L) {M : WPSource.GeometricMarkingGroup puncturedTorus.P}
    (C : BorderedWP.InversePrecompositionAction puncturedTorus.P L M)
    {m : RealModel 1 → BorderedWP.MarkedClass puncturedTorus.P L} {x : RealModel 1}
    (hm : Represented m x) (b : MappingClass puncturedTorus.P M) (v w : RealModel 1) :
    cuffPairing (sectionFN F (zero_is_section (intrinsicFN F)))
      (BorderedWP.move puncturedTorus.P L C b ∘ m) x v w =
        cuffPairing (intrinsicFN F) m x v w := by
  obtain ⟨⟨B⟩, R, hp⟩ := torus_deck ⟨E⟩
  rw [cuff_zero_origin]
  exact cuff_invariant F C B rfl R hp hm b v w

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
