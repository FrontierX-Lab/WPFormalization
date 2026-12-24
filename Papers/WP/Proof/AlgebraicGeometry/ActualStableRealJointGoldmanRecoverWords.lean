import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanRecoverScale

/-! Recover the original holonomy frame from one nonzero upper square. -/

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

open SmoothCurves WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Uniqueness
open WP.V5.Local.BasedCarrier WP.V5.Local.BorderedWP.TraceCoordinates
open WP.V5.Stage1.MarkedPantsFamilyProposal WP.V5.Task2.CriticalMoving
open WP.V5.Spectral.ParabolicPairProof

local notation "SL₂" => SL(2, ℝ)
local notation "mD" => WP.Geometry.HyperbolicModel.Axial.diagonal
local notation "tr" A:max => Matrix.trace (Subtype.val (A : SL(2, ℝ)))
local notation "up" => ((0, 1, 0, 1) : Slot)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E}
  {l t : E → ℝ} {B : E → SL(2, ℝ)}

open WP.Geometry.HyperbolicCollar
open FreeGroup (of)

def smoothWords (v : E → Raw) (p₀ : E) : Subgroup Word where
  carrier := {b | Liftable (fun z => (v z).val.hom b) p₀}
  one_mem' := (Liftable.const 1).congr (Eventually.of_forall fun z => (map_one (v z).val.hom).symm)
  mul_mem' := by
    intro a b ha hb
    exact (Liftable.mul ha hb).congr
      (Eventually.of_forall fun z => (map_mul (v z).val.hom a b).symm)
  inv_mem' := by
    intro a ha
    exact (Liftable.inv ha).congr (Eventually.of_forall fun z => (map_inv (v z).val.hom a).symm)

theorem all_free_words {K H : Subgroup Word} (B : FreeGroup Bool ≃* K)
    (ha : (B (of false)).val ∈ H) (hb : (B (of true)).val ∈ H) : K ≤ H := by
  intro y hy
  obtain ⟨w, he⟩ := B.surjective ⟨y, hy⟩
  rw [← show (B w).val = y from congrArg Subtype.val he]
  clear he
  induction w using FreeGroup.induction_on with
  | one => simp
  | of b => cases b <;> assumption
  | inv_of b hb => simpa only [map_inv, Subgroup.coe_inv] using H.inv_mem hb
  | mul a b ha hb => simpa only [map_mul, Subgroup.coe_mul] using H.mul_mem ha hb

theorem read_scale {v : E → Raw} {b : Word}
    (ht : b ∈ smoothWords (conjugated v (mD ∘ t)) p)
    (hs : ContDiffAt ℝ 1 (fun z => Holonomy.test up ((v z).val.hom b)) p)
    (hp : 0 < Holonomy.test up ((v p).val.hom b)) : ContDiffAt ℝ 1 t p := by
  have ha := test_regular ht up
  let f z := Holonomy.test up ((v z).val.hom b)
  let q z := Holonomy.test up ((conjugated v (mD ∘ t) z).val.hom b)
  have he (z) : q z = Real.exp (2 * -t z) * f z := by
    unfold q f
    rw [conjugated_hom, Function.comp_apply, ← diagonal_upper, ← diagonal_inv, map_inv,
      inv_inv]
  have hq : 0 < q p := (he p).symm ▸ mul_pos (Real.exp_pos _) hp
  apply (((hs.log hp.ne').sub (ha.log hq.ne')).div_const 2).congr_of_eventuallyEq
  filter_upwards [hs.continuousAt.eventually (lt_mem_nhds hp)] with z hz
  change t z = (Real.log (f z) - Real.log (q z)) / 2
  rw [he, Real.log_mul (Real.exp_ne_zero _) (ne_of_gt hz), Real.log_exp]
  ring

theorem undo_scale (v : E → Raw) (ht : ContDiffAt ℝ 1 t p) :
    smoothWords (conjugated v (mD ∘ t)) p ≤ smoothWords v p := by
  have h : Liftable (fun z => proj (mD (t z))) p :=
    ⟨_, Entries.diag ht, Eventually.of_forall fun _ => rfl⟩
  intro b hb
  apply ((h.mul hb).mul h.inv).congr
  refine Eventually.of_forall fun z => ?_
  dsimp only
  rw [conjugated_hom, Function.comp_apply]
  group

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
