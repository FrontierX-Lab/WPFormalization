import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNHolonomyAxialPair

/-! Quadratic matrix coordinates separate projective holonomies. -/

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
variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

abbrev Slot := Fin 2 × Fin 2 × Fin 2 × Fin 2

def quad (r : Slot) (A : SL₂) : ℝ := A r.1 r.2.1 * A r.2.2.1 r.2.2.2

def test (r : Slot) (p : PSL2) : ℝ := quad r (QuotientGroup.mk_surjective p).choose

theorem test_proj (r : Slot) (A : SL₂) : test r (proj A) = quad r A := by
  unfold test
  rcases sl_mk_eq_sign _ A (QuotientGroup.mk_surjective (proj A)).choose_spec with h|h
  · rw [h]
  rw [h,quad,quad]
  exact neg_mul_neg _ _

theorem test_regular {u : E → PSL2} {x : E} (h : Liftable u x) (r : Slot) :
    ContDiffAt ℝ 1 (fun z => test r (u z)) x := by
  obtain ⟨A,hA,hf⟩ := h
  apply ((hA r.1 r.2.1).mul (hA r.2.2.1 r.2.2.2)).congr_of_eventuallyEq
  filter_upwards [hf] with z hz
  rw [← hz,test_proj]
  rfl

theorem test_separates (u v : PSL2) (h : ∀ r, test r u = test r v) : u = v := by
  obtain ⟨A,ha⟩ := QuotientGroup.mk_surjective u
  obtain ⟨B,hb⟩ := QuotientGroup.mk_surjective v
  have hq (i j k l : Fin 2) : A i j * A k l = B i j * B k l := by
    have ht := h (i,j,k,l)
    rw [← show proj A = u from ha,← show proj B = v from hb,test_proj,test_proj] at ht
    exact ht
  have hn : ∃ i j, A i j ≠ 0 := by
    by_contra! hi
    have he := A.property
    rw [Matrix.det_fin_two] at he
    simp [hi] at he
  obtain ⟨i,j,hij⟩ := hn
  rw [← ha,← hb]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show (A i j)^2 = (B i j)^2 by
      rw [sq,sq,hq]) with h'|h'
  · have he : A = B := by
      apply Subtype.ext
      ext k l
      apply mul_left_cancel₀ hij
      rw [hq i j k l,h']
    rw [he]
  have he : A = -B := by
    apply Subtype.ext
    ext k l
    apply mul_left_cancel₀ hij
    change A i j * A k l = A i j * -B k l
    rw [hq i j k l,h',neg_mul_neg]
  rw [he]
  exact projective_class_neg_eq _

namespace Pair

variable (Q : Pair P L)

theorem normalized (x : X₀) : ∃ a : Raw, BorderedWP.toMarkedClass a = x ∧
    ActualMarkedFrickePairNormalized Q.a Q.b a := by
  obtain ⟨a,ha,hb⟩ := actual_marked_fricke_normalize_given_axial_pair (rep x)
    Q.a Q.b (Q.first _) (Q.second _) (Q.independent _)
  exact ⟨a,ha.trans (rep_class x),hb⟩

def normalizedRep (x : X₀) := (Q.normalized x).choose

def read (w : Deck G.val × Slot) (x : X₀) : ℝ := test w.2 ((Q.normalizedRep x).val.hom w.1)

theorem separates (x y : X₀) (h : ∀ i, Q.read i x = Q.read i y) : x = y := by
  have he : Q.normalizedRep x = Q.normalizedRep y := by
    apply Subtype.ext
    apply (show Function.Injective (fun v : FN.Representation G => v.hom) from by
      rintro ⟨a⟩ ⟨b⟩ h'
      exact congrArg FN.Representation.mk h')
    ext w
    exact test_separates _ _ fun r => h (w,r)
  exact (Q.normalized x).choose_spec.1.symm.trans
    ((congrArg BorderedWP.toMarkedClass he).trans (Q.normalized y).choose_spec.1)

end Pair

end Holonomy

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
