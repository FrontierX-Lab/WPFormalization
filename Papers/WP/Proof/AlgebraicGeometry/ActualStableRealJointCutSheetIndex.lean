import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutSheetRest

/-! Distinct weight and phase functions as the chart index. -/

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

variable (A : Phase h p q)


def sheetPair (b : B₀) : (X₀ → ℝ) × (X₀ → ℝ) :=
  (sheetRest h A ∘ move (P₀) 0 C₀ b,phase h A ∘ move (P₀) 0 C₀ b)

def Sheet := Set.range (sheetPair h A)

def sheet (b : B₀) : Sheet h A := ⟨_,b,rfl⟩

theorem sheet_surjective : Function.Surjective (sheet h A) := by
  rintro ⟨z,b,rfl⟩
  exact ⟨b,rfl⟩

private theorem sheet_lift (e : Equiv.Perm (B₀))
    (hw : ∀ a b, sheet h A (e a) = sheet h A (e b) ↔ sheet h A a = sheet h A b) :
    ∃ f : Equiv.Perm (Sheet h A), ∀ b, f (sheet h A b) = sheet h A (e b) := by
  let r := Function.surjInv (sheet_surjective h A)
  have hr : ∀ z, sheet h A (r z) = z := Function.surjInv_eq _
  let g (z) := sheet h A (e (r z))
  have hg : ∀ b, g (sheet h A b) = sheet h A (e b) := fun b => (hw _ _).mpr (hr _)
  have hb : Function.Bijective g := by
    constructor
    · intro u v hu
      exact (hr u).symm.trans (((hw _ _).mp hu).trans (hr v))
    intro v
    obtain ⟨b,rfl⟩ := sheet_surjective h A v
    exact ⟨sheet h A (e.symm b),(hg _).trans (by rw [e.apply_symm_apply])⟩
  exact ⟨Equiv.ofBijective g hb,hg⟩

theorem sheet_eq (a b : B₀) : sheet h A a = sheet h A b ↔ ∀ z,
    sheetRest h A (move (P₀) 0 C₀ a z) = sheetRest h A (move (P₀) 0 C₀ b z) ∧
    phase h A (move (P₀) 0 C₀ a z) = phase h A (move (P₀) 0 C₀ b z) := by
  constructor
  · intro he z
    exact ⟨congrArg (fun u : Sheet h A => u.val.1 z) he,
      congrArg (fun u : Sheet h A => u.val.2 z) he⟩
  exact fun he => Subtype.ext (Prod.ext (funext fun z => (he z).1) (funext fun z => (he z).2))

theorem sheet_shift (k : ℤ) :
    ∃ e : Equiv.Perm (Sheet h A), ∀ (b : Sheet h A) (x : X₀),
      (e b).val.1 x = b.val.1 x ∧ (e b).val.2 x = b.val.2 x + k := by
  obtain ⟨d,hd⟩ := waistTurn_integer A.F A.j k
  have hh (b : B₀) (x : X₀) : move (P₀) 0 C₀ (Equiv.mulLeft d b) x =
      waistTurn A.F A.j k (move (P₀) 0 C₀ b x) :=
    ((C₀).action.mul_smul d b x).trans (hd _).symm
  have he (a b) : sheet h A (Equiv.mulLeft d a) = sheet h A (Equiv.mulLeft d b) ↔
      sheet h A a = sheet h A b := by
    simp only [sheet_eq,hh,sheetRest_shift,phase_shift,add_left_inj]
  obtain ⟨e,hf⟩ := sheet_lift h A _ he
  refine ⟨e,fun b x => ?_⟩
  obtain ⟨u,rfl⟩ := sheet_surjective h A b
  rw [hf]
  simp only [sheet,sheetPair,Function.comp_apply,hh,sheetRest_shift,phase_shift,and_self]

theorem sheet_change (d : B₀) :
    ∃ e : Equiv.Perm (Sheet h A), ∀ (b : Sheet h A) (x : X₀),
      (e b).val.1 x = b.val.1 (move (P₀) 0 C₀ d x) ∧
      (e b).val.2 x = b.val.2 (move (P₀) 0 C₀ d x) := by
  have hh (b : B₀) (x : X₀) : move (P₀) 0 C₀ (Equiv.mulRight d b) x =
      move (P₀) 0 C₀ b (move (P₀) 0 C₀ d x) := (C₀).action.mul_smul b d x
  have he (a b) : sheet h A (Equiv.mulRight d a) = sheet h A (Equiv.mulRight d b) ↔
      sheet h A a = sheet h A b := by
    simp only [sheet_eq,hh]
    refine ⟨fun h' x => ?_,fun h' x => h' _⟩
    have hv : move (P₀) 0 C₀ d (move (P₀) 0 C₀ d⁻¹ x) = x := by
      refine ((C₀).action.mul_smul d d⁻¹ x).symm.trans ?_
      rw [mul_inv_cancel]
      exact (C₀).action.one_smul _
    simpa only [hv] using h' (move (P₀) 0 C₀ d⁻¹ x)
  obtain ⟨e,hf⟩ := sheet_lift h A _ he
  refine ⟨e,fun b x => ?_⟩
  obtain ⟨u,rfl⟩ := sheet_surjective h A b
  rw [hf]
  simp only [sheet,sheetPair,Function.comp_apply,hh,and_self]

end Physical.Surgery
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
