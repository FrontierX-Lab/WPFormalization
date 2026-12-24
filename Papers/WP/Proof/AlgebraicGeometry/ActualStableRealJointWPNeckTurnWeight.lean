import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckTurnAllocation

/-! Invariant transverse weights and their real phases under all markings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource


namespace Physical.Surgery
open WP.V5.Local.BorderedWP
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Holonomy.Goldman.Periods Origin Origin.Observation
open scoped UpperHalfPlane MatrixGroups
open ComplexEtale.Forget
open Collision
open Surface.Realizable Physical.Surgery ShortExit
open WP.Geometry.HyperbolicGaps.Normal.BasedPair WP.V5.Local.CoreMarking
variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "P₀" => actualWPPeripheral g n h
local notation "R₀" => actualWPReference g n h
local notation "X₀" => BorderedWP.MarkedClass (P₀) 0
local notation "I₀" => Fin (WP.dimension g n)
local notation "U₀" => BorderedWP.Moduli (P₀) 0
local notation "M₀" => actualGeometricMarkingGroup (P₀)
local notation "C₀" => actualBorderedInversePrecompositionAction (P₀) 0 M₀
local notation "B₀" => MappingClass (P₀) M₀
local notation "Raw" => BorderedWP.MarkedRepresentation (P₀) 0
local notation "V" => RealModel (WP.dimension g n)
variable {p q : Fin n}

open Holonomy

local notation "L₀" => I₀ → ℝ
variable (A : TurnCover h p q)
local notation "Slot" => A.I × (B₀)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : WithTop ℕ∞}

def turnScale (i : A.I) (x : X₀) := allocation A.key (fun j => mass h (A.seed j) x) i

def turnWeight (i : Slot) (x : X₀) :=
  turnScale h A i.1 x * rest h (A.seed i.1) (move (P₀) 0 C₀ i.2 x)

def turnAngle (i : Slot) (x : X₀) := phase h (A.seed i.1) (move (P₀) 0 C₀ i.2 x)

theorem turnWeight_nonneg (i : Slot) (x : X₀) : 0 ≤ turnWeight h A i x :=
  mul_nonneg (allocation_nonneg A.key (fun _ => mass_nonneg h _ _) _) (rest_nonneg h _ _)

theorem turnWeight_invariant (hs : 2 < 2 * g + (n - 2)) (hp : p ≠ q)
    (i : Slot) (t : ℝ) (x : X₀) :
    turnWeight h A i (pairTurn h p q t x) = turnWeight h A i x := by
  unfold turnWeight turnScale
  simp only [mass_invariant h _ hs hp,pairTurn_marking h hs hp,rest_invariant h _ hs hp]

theorem turnAngle_shift (hs : 2 < 2 * g + (n - 2)) (hp : p ≠ q)
    (i : Slot) (x : X₀) (hx : turnWeight h A i x ≠ 0) (t : ℝ) :
    turnAngle h A i (pairTurn h p q t x) = turnAngle h A i x + t := by
  have hr : rest h (A.seed i.1) (move (P₀) 0 C₀ i.2 x) ≠ 0 := right_ne_zero_of_mul hx
  unfold turnAngle
  rw [pairTurn_marking h hs hp,phase_turn h _ hs _ (rest_short h _ _ hr)]

theorem turn_prod {T : Type} (U : Finset T) {x : E} (f : E → T → ℝ)
    (hf : ∀ t, ContDiffAt ℝ k (fun z => f z t) x) :
    ContDiffAt ℝ k (fun z => ∏ t ∈ U, f z t) x := by
  classical
  induction U using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact contDiffAt_const
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i).mul ih

theorem turnWeight_regular {m : E → X₀} {x : E} (hk : k ≤ ∞)
    (hu : TurnPlot h (p := p) (q := q) k m x) (i : Slot) :
    ContDiffAt ℝ k (turnWeight h A i ∘ m) x ∧ ContDiffAt ℝ k (turnAngle h A i ∘ m) x := by
  have hv (j) := mass_regular h (A.seed j) hk hu
  have ht : ContDiffAt ℝ k (turnScale h A i.1 ∘ m) x := by
    refine ContDiffAt.mul (turn_prod _ (fun z j => 1 - activate (mass h (A.seed j) (m z)))
      (fun j => ?_)) ?_
    · exact contDiffAt_const.sub ((activate_smooth.of_le hk).contDiffAt.comp x (hv j))
    exact ((portion_smooth _).of_le hk).comp x (hv i.1)
  have hB := hu.2 (A.seed i.1) i.2
  exact ⟨ht.mul hB.1,hB.2⟩

theorem turnWeight_period :
    ∃ e : Equiv.Perm (Slot), ∀ i x, turnWeight h A (e i) x = turnWeight h A i x ∧
      turnAngle h A (e i) x = turnAngle h A i x - 1 := by
  choose d hd using fun j => phase_period h (A.seed j) (-1)
  let e : Equiv.Perm (Slot) :=
    ⟨fun i => (i.1,d i.1 i.2),fun i => (i.1,(d i.1).symm i.2),
      fun i => Prod.ext rfl ((d i.1).symm_apply_apply _),
      fun i => Prod.ext rfl ((d i.1).apply_symm_apply _)⟩
  refine ⟨e,fun i x => ?_⟩
  dsimp only [turnWeight,turnAngle,e,Equiv.coe_fn_mk]
  rw [(hd i.1 i.2 x).1,(hd i.1 i.2 x).2,Int.cast_neg,Int.cast_one,← sub_eq_add_neg]
  exact ⟨rfl,rfl⟩

theorem turnWeight_marking (b : B₀) :
    ∃ e : Equiv.Perm (Slot), ∀ i x,
      turnWeight h A i (move (P₀) 0 C₀ b x) = turnWeight h A (e i) x ∧
      turnAngle h A i (move (P₀) 0 C₀ b x) = turnAngle h A (e i) x := by
  refine ⟨Equiv.prodCongr (Equiv.refl _) (Equiv.mulRight b), fun i x => ?_⟩
  have he : move (P₀) 0 C₀ i.2 (move (P₀) 0 C₀ b x) = move (P₀) 0 C₀ (i.2*b) x :=
    ((C₀).action.mul_smul i.2 b x).symm
  unfold turnWeight turnScale turnAngle
  simp only [mass_marking,he]
  exact ⟨rfl,rfl⟩

end Physical.Surgery
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
