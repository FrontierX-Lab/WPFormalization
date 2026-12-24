import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanPointedRecut
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointRelabel
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanEndReindex

/-! Positive permutation of the actual holonomy pairing on any two forward cuts. -/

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

open WP.V5.BoundaryRelabelProposal
variable {τ : Equiv.Perm (Fin n)} (r : PeripheralRelabelling P τ)

theorem regular_relabel (hu : Regular u x) : Regular (r.move P L ∘ u) x :=
  fun b => hu (r.deck b)

theorem surface_relabel (hn : 0 < n)
    (hP : ∀ i, IsConj (P.generator (τ i)) (r.deck (P.generator i)))
    (hu : Regular u x) (R : Cut D j)
    (hp : ∀ b ∈ ends R, ForwardEnd P b) (he : (ends R).length = n)
    {D' : ReferencePants G P g} {k : Fin d₀} (S : Cut D' k)
    (hq : ∀ b ∈ ends S, ForwardEnd P b) (hf : (ends S).length = n) (v w : V) :
    surfaceFunctional (regular_relabel r hu) S (fun a ha => (hq a ha).peripheral) w v =
      surfaceFunctional hu R (fun a ha => (hp a ha).peripheral) w v := by
  have ha := regular_relabel r hu
  obtain ⟨z,hz,heq⟩ := pointed_surface hn hu R hp he v w
  have hz' : cup (r.move P L (u x)) (velocity ha v) (velocity ha w) = diff (z ∘ r.deck) := by
    funext b c
    change cup (u x) (velocity hu v) (velocity hu w) (r.deck b) (r.deck c) = _
    rw [hz,diff,diff,Function.comp_apply,Function.comp_apply,Function.comp_apply,map_mul]
  rw [heq,surface_all_ends ha S hq hf v w hz']
  refine Eq.trans ?_ (Equiv.sum_comp τ _)
  refine Finset.sum_congr rfl fun b _ => ?_
  have hb : Peripheral P (P.generator b) := ⟨b,1,Or.inl (by simp)⟩
  obtain ⟨X,hX⟩ := peripheral_velocity ha v hb
  obtain ⟨Y,hY⟩ := peripheral_velocity ha w hb
  have hx : velocity hu v (r.deck (P.generator b)) = cob (u x) X (r.deck (P.generator b)) := hX
  have hy : velocity hu w (r.deck (P.generator b)) = cob (u x) Y (r.deck (P.generator b)) := hY
  rw [residue_value (velocity_cocycle ha v) (velocity_cocycle ha w) hz' hX hY,
    ConjClasses.mk_eq_mk_iff_isConj.mpr (hP b),
    residue_value (velocity_cocycle hu v) (velocity_cocycle hu w) hz hx hy]
  rfl

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
