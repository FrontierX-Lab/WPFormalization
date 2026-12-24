import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanTurnStrip

/-! Invariance of an oriented relative pairing on a fixed physical cut. -/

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

variable {u' : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P L}
local notation "Z₁" => BorderedWP.toMarkedClass ∘ u'

theorem framed_turn (hu : Regular u x) (hu' : Regular u' x) (k : PSL2)
    (R : Cut D j) (hp : ∀ b ∈ ends R, Peripheral P b)
    (hl : ∀ a ∈ componentStabilizer (D.axis j) (D.sides j).left, OnShore u u' x 1 a)
    (hr : ∀ a ∈ componentStabilizer (D.axis j) (D.sides j).right, OnShore u u' x k a)
    (hs : ∀ S : NonseparatingSides (D.sides j), ∀ᶠ z in 𝓝 x,
      (u' z).val.hom S.stableLetter = k * (u z).val.hom S.stableLetter * 1)
    (v w : V) : surfaceFunctional hu' R hp w v = surfaceFunctional hu R hp w v := by
  change pairing R _ _ _ _ = pairing R _ _ _ _
  unfold pairing
  apply congrArg₂ (· - ·)
  · rcases R with R | R
    · exact congrArg₂ (· + ·) (shore_chain hu hu' R.left.supported hl v w)
        (shore_chain hu hu' R.right.supported hr v w)
    have he : (D.axis j).deck ∈ wallStabilizer (D.axis j) := by
      rw [(D.sides j).edgeCyclic]
      exact Subgroup.mem_zpowers _
    exact congrArg₂ (· + ·) (shore_chain hu hu' R.body.supported hl v w)
      (shore_strip hu hu' (hr _ ((D.sides j).edgeRight he))
        (hl _ (R.seam.conjugateEdgeLeft ⟨_,he⟩)) (hs R.seam) v w)
  · apply shore_penalty hu hu' R hp _ v w
    intro b hb
    rcases R with R | R
    · rcases List.mem_append.mp hb with h | h
      · exact ⟨1,hl _ (R.left.ends_inside b h)⟩
      exact ⟨k,hr _ (R.right.ends_inside b h)⟩
    exact ⟨1,hl _ (R.body.ends_inside b hb)⟩

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
