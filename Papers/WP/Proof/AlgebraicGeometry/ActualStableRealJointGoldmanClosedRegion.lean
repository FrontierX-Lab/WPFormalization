import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanClosedShift

/-! Primitives on chamber stabilizers are compatible under arbitrary deck translates. -/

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


open WP WP.External WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
  WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Local.CoreMarking WP.V5.Local.CoreCover WP.V5.Local.CuspLabels
open WP.V5.Stage1.DisjointCarriers WP.V5.Stage1.CoherentLift WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open scoped UpperHalfPlane MatrixGroups

open WP.V5.ActualCutFibre WP.V5.ReindexedCut WP.External.HyperbolicPacking
open FiniteCut.GlobalFactory WP.V5.Local.Statements WP.V5.Local.BorderedSource

open WP.V5.Task2.CriticalMoving.Joint (lift_action)
open scoped Pointwise

namespace Shore
variable {R : CofiniteSurfaceGroup}
local notation "Word" => Deck R.val
variable (f : Deck R.val → Deck R.val → ℝ)
  (hf : ∀ a b c, barBoundary f a b c = 0)


def OnRegion (U : Set ℍ) (z : Word → ℝ) : Prop :=
  ∀ a b : Word, a • U = U → b • U = U → f a b = z b - z (a * b) + z a

def Regional (U : Set ℍ) (Z : Set ℍ → Word → ℝ) : Prop :=
  OnRegion f U (Z U) ∧ ∀ (t a : Word), a • U = U →
    Z (t • U) (t * a * t⁻¹) + shiftTerm f t a = Z U a

theorem translated_mem {U V : Set ℍ} {t a : Word} (ht : t • U = V) (ha : a • U = U) :
    (t * a * t⁻¹) • V = V := by
  rw [← ht,mul_smul,mul_smul,inv_smul_smul,ha]

theorem OnRegion.shift {U : Set ℍ} {z : Word → ℝ} (h : OnRegion f U z)
    (t a : Word) (ht : t • U = U) (ha : a • U = U) :
    z (t * a * t⁻¹) + shiftTerm f t a = z a := by
  have h₁ := h t a ht ha
  have h₂ := h _ t (translated_mem ht ha) ht
  rw [inv_mul_cancel_right] at h₂
  unfold shiftTerm
  linarith

include hf in
theorem pull_region {U V : Set ℍ} {t : Word} (ht : t • U = V)
    {z w : Word → ℝ} (h : OnRegion f V z)
    (he : ∀ a : Word, a • U = U → w a = z (t * a * t⁻¹) + shiftTerm f t a) :
    OnRegion f U w := by
  intro a b ha hb
  have hx := h _ _ (translated_mem ht ha) (translated_mem ht hb)
  rw [show t * a * t⁻¹ * (t * b * t⁻¹) = t * (a * b) * t⁻¹ by group] at hx
  rw [he a ha,he b hb,he (a*b) (by rw [mul_smul,hb,ha])]
  linarith only [hx,shift_pair f hf t a b]

include hf in
theorem region_family {ι : Type} (V : ι → Set ℍ)
    (hV : ∀ i j (d : Word), d • V i = V j → i = j)
    (h : ∀ i, ∃ z, OnRegion f (V i) z) :
    ∃ Z : Set ℍ → Word → ℝ, ∀ (U : Set ℍ) (i : ι) (d : Word),
      d • U = V i → Regional f U Z := by
  classical
  choose z hz using h
  let A (U : Set ℍ) (a : Word) (r : ℝ) := ∃ (i : ι) (d : Word),
    d • U = V i ∧ z i (d * a * d⁻¹) + shiftTerm f d a = r
  let Z (U : Set ℍ) (a : Word) := if h : ∃ r, A U a r then h.choose else 0
  have he (U : Set ℍ) (i : ι) (d : Word) (hd : d • U = V i)
      (a : Word) (ha : a • U = U) :
      Z U a = z i (d * a * d⁻¹) + shiftTerm f d a := by
    have h₀ : ∃ r, A U a r := ⟨_,i,d,hd,rfl⟩
    rw [show Z U a = _ from dite_eq_left h₀]
    obtain ⟨j,b,hb,hr⟩ := h₀.choose_spec
    let t := b * d⁻¹
    have ht : t • V i = V j := by rw [← hd,mul_smul,inv_smul_smul,hb]
    have hij := hV i j t ht
    subst j
    have h₁ := OnRegion.shift f (hz i) t _ ht (translated_mem hd ha)
    have h₂ := shift_mul f hf t d a
    rw [show t * (d * a * d⁻¹) * t⁻¹ = b * a * b⁻¹ by dsimp only [t]; group] at h₁
    rw [show t * d = b by simp [t]] at h₂
    linarith only [h₁,h₂,hr]
  refine ⟨Z,fun U i d hd => ⟨pull_region f hf hd (hz i) (he U i d hd),?_⟩⟩
  intro t a ha
  have he' : (d * t⁻¹) • t • U = V i := by rw [mul_smul,inv_smul_smul,hd]
  rw [he U i d hd a ha,he _ i _ he' _ (translated_mem rfl ha)]
  rw [show d * t⁻¹ * (t * a * t⁻¹) * (d * t⁻¹)⁻¹ = d * a * d⁻¹ by group]
  have h₁ := shift_mul f hf (d * t⁻¹) t a
  rw [inv_mul_cancel_right] at h₁
  linarith

end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
