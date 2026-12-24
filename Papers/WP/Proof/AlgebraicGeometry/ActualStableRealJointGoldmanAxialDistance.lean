import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanSingleSide

/-! Recover all angle increments from geometric support and axial displacements. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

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



open Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP



variable {hr} {N : Scalar hr L} {i : Index (families hr)}
    {x : RealModel (WP.dimension g n)}
    {u : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P L}
    {hu : Regular u x}
    (S : Relative.Symbol (Physical.Liouville.weight N i) (complexify (WP.dimension g n) x))
    {φ : S.Index → Model (WP.dimension g n) × ℂ → ℝ}

local notation "c₀" => complexify (WP.dimension g n)
local notation "J₀" => Hermitian.J (WP.dimension g n)


open Origin Observation
local notation "Slots" => Fin (2 * WP.dimension g n)
local notation "Z₀" => BorderedWP.toMarkedClass ∘ u


local notation "Z" => Model (WP.dimension g n) × Model (WP.dimension g n)
local notation "I₀" => Fin (WP.dimension g n)
local notation "Δ" => diagonalMap (WP.dimension g n)
variable {A : (Model (WP.dimension g n) × Model (WP.dimension g n)) → ℂ}
    {T : Fin (WP.dimension g n) → (Model (WP.dimension g n) × Model (WP.dimension g n)) → ℂ}
    {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P L}
    {θ : RealModel (WP.dimension g n) → Fin (pantsDimension g n) → ℝ}


local notation "M₀" => BorderedWP.Moduli P L
variable {J : Identification g C} {H : BorderedWP.Moduli P L → ℝ}


local notation "up" => ((0,1,0,1) : Slot)
variable {Q R : Pair P L}


def Around (D : ReferencePants G P g) (j : I₀) (Q R : Pair P L) : Prop :=
  Opposite D j Q R ∧ ∀ k, k ≠ j → OnOneSide D k Q R

theorem distance_step (q : X₀) {j : I₀} (h : Around D j Q R) (s : L₀) (k : I₀) (t : ℝ) :
    axialDistance Q R (shift F q (Function.update s k (s k + t))) =
      axialDistance Q R (shift F q s) + if j = k then t else 0 := by
  have he : toMarkedClass (Q.normalizedRep (shift F q s)) = shift F q s :=
    (Q.normalized _).choose_spec.1
  rw [← turn_step F k t he]
  by_cases hj : j = k
  · subst k
    rw [ite_eq_left rfl]
    exact same_turn F _ h.1 t
  rw [ite_eq_right hj,add_zero]
  exact other_turn F _ (h.2 k (Ne.symm hj)) t

theorem distance_shift (q : X₀) {j : I₀} (h : Around D j Q R) (s : L₀) :
    axialDistance Q R (shift F q s) = axialDistance Q R q + s j := by
  let w := fun (S : Finset I₀) (k : I₀) => if k ∈ S then s k else 0
  have he (S : Finset I₀) :
      axialDistance Q R (shift F q (w S)) = axialDistance Q R q + w S j := by
    induction S using Finset.induction_on with
    | empty =>
      rw [show w ∅ = 0 by funext k; simp [w],shift_zero,Pi.zero_apply,add_zero]
    | @insert k S hk ih =>
      have ht : w (insert k S) = Function.update (w S) k (w S k + s k) := by
        funext i
        by_cases hi : i = k
        · simp [w,hi,hk]
        simp [w,hi]
      rw [ht,distance_step F q h,ih]
      by_cases hj : j = k
      · simp [hj,add_assoc]
      simp [hj]
  simpa [w] using he Finset.univ

theorem distance_gap (q r : X₀) {j : I₀} (h : Around D j Q R) (he : waist D q = waist D r) :
    axialDistance Q R r - axialDistance Q R q = raw F r j - raw F q j := by
  have hl : logs D q = logs D r := by
    funext k
    exact congrArg Real.log (congrFun he k)
  have hv := distance_shift F q h (raw F r - raw F q)
  rw [shift_gap F q r hl,Pi.sub_apply] at hv
  exact sub_eq_iff_eq_add'.mpr hv

theorem aligned_of_words {a b : I₀ → Pair P L}
    (h : ∀ j, Around D j (a j) (b j))
    (he : ∀ᶠ y in 𝓝 x, ∀ j, θ y j = axialDistance (a j) (b j) (m y)) :
    Aligned F m θ x := by
  filter_upwards [he] with y hy
  intro hm
  funext j
  rw [Pi.sub_apply,hy,he.self_of_nhds,Pi.sub_apply]
  exact distance_gap F _ _ (h j) hm.symm

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
