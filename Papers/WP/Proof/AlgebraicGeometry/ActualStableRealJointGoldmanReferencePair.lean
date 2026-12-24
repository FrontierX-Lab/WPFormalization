import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanAmbientDegree
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanPeripheralTotal

/-! The actual Fuchsian cusp labelling detects every pair of marked ends. -/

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

open WP.V5.Stage1.CoherentLift WP.V5.Local.MarkedReference WP.V5.Spectral.ActualCuspCountProof

theorem reference_absolute (P : PeripheralSystem G.val n) (t i : Fin n) :
    ∃ χ : Word → ℝ, (∀ a c, χ (a * c) = χ a + χ c) ∧ ∀ k,
      |χ (P.generator k)| = |(if t = k then 1 else 0) - (if i = k then 1 else 0)| := by
  classical
  let l := classicalLift (Deck G.val) G.val.property.2
  let := classicalLift_discrete (Deck G.val) G.val.property.2
  let := classicalLift_free (Deck G.val) G.val.property.2
  let e := peripheralCuspClassEquiv G.val l P
  obtain ⟨f,hf,hk⟩ := ambient_cusp_pair l.group (actual_reference_native_finite_area G l)
    (e t) (e i)
  refine ⟨fun a => f (l.equivalence.symm a), ?_, fun k => ?_⟩
  · intro a b
    simp only [map_mul,hf]
  change |f (peripheralPrimitive G.val l P k).val| = _
  rw [← absolute_character_class l.group f hf]
  have h := hk (e k)
  simp only [Equiv.apply_eq_iff_eq] at h
  exact h

theorem reference_pair_at (P : PeripheralSystem G.val n) (t i : Fin n) (hti : t ≠ i) :
    ∃ χ : Word → ℝ, (∀ a c, χ (a * c) = χ a + χ c) ∧ χ (P.generator t) = 1 ∧
      (χ (P.generator i) = 1 ∨ χ (P.generator i) = -1) ∧
      ∀ k, t ≠ k → i ≠ k → χ (P.generator k) = 0 := by
  obtain ⟨f,hf,hk⟩ := reference_absolute (G := G) P t i
  have ht : |f (P.generator t)| = 1 := by simpa [Ne.symm hti] using hk t
  have hi : |f (P.generator i)| = 1 := by simpa [hti] using hk i
  let χ (a : Word) := f a / f (P.generator t)
  have hn : f (P.generator t) ≠ 0 := abs_ne_zero.mp (ht ▸ one_ne_zero)
  refine ⟨χ,fun a b => ?_, div_self hn, ?_, fun k ht' hi' => ?_⟩
  · unfold χ
    rw [hf,add_div]
  · have h : |χ (P.generator i)| = 1 := by unfold χ; rw [abs_div, ht, hi, div_one]
    exact (abs_eq (zero_le_one' ℝ)).mp h
  have h : f (P.generator k) = 0 := by simpa [ht',hi'] using hk k
  simp [χ,h]

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
