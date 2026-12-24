import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleActionForm

/-! Positivity forces the full Jacobian rank of the generated cuff and twist coordinates. -/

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


def angles (T : I₀ → Z → ℂ) (x : V) (j : I₀) := realPart (T j) x

def measurements (D : ReferencePants G P g) (m : V → X₀) (j : I₀) := cuff D j ∘ m

include F in
theorem phase_smooth (hm : Represented m x)
    (h : Generated (N.value i) (measurements D m) T A x) :
    ContDiffAt ℝ 1 (paired D m (angles T)) x := by
  apply paired_regular _ _ _ (hm.cuff_regular F)
  apply contDiffAt_pi.mpr
  intro j
  exact (parts_smooth (h.self_of_nhds.2.1 j).1).1.of_le (by simp)

theorem phase_projection {f : V → V} (h : ContDiffAt ℝ 1 f x) (j : Slots) (w : V) :
    dir w (fun z => f z j) x = fderiv ℝ f x w j := by
  let p : V →L[ℝ] ℝ := ContinuousLinearMap.proj j
  exact congrArg (fun e : V →L[ℝ] ℝ => e w)
    (p.hasFDerivAt.comp x (h.differentiableAt one_ne_zero).hasFDerivAt).fderiv

theorem phase_derivative (h : ContDiffAt ℝ 1 (paired D m θ) x) (w : V) (j : I₀) :
    dir w (measurements D m j) x = fderiv ℝ (paired D m θ) x w (ordered d₀ (.inl j)) ∧
      dir w (fun z => θ z j) x = fderiv ℝ (paired D m θ) x w (ordered d₀ (.inr j)) := by
  have h₁ : (fun z => paired D m θ z (ordered d₀ (.inl j))) = measurements D m j :=
    funext fun z => paired_length m θ z j
  have h₂ : (fun z => paired D m θ z (ordered d₀ (.inr j))) = (fun z => θ z j) := by
    funext z
    rw [← split_twist g n (paired D m θ z) j,paired,MeasurableEquiv.apply_symm_apply]
  rw [← h₁,← h₂]
  exact ⟨phase_projection h _ _,phase_projection h _ _⟩

include F in
theorem phase_rank (hx : x ∈ smoothOpen hr i) (hm : Represented m x) (hp : N.Positive i x)
    (h : Generated (N.value i) (measurements D m) T A x) :
    Function.Injective (fderiv ℝ (paired D m (angles T)) x) := by
  have hs := phase_smooth F hm h
  intro v w hv
  let z := v - w
  have hz : fderiv ℝ (paired D m (angles T)) x z = 0 :=
    (map_sub _ _ _).trans (sub_eq_zero.mpr hv)
  by_contra hh
  have he := hp z (sub_ne_zero.mpr hh)
  rw [levi_generated hx h (fun j => (hm.cuff_regular F j).differentiableAt one_ne_zero)] at he
  apply (ne_of_gt he)
  apply Finset.sum_eq_zero
  intro j _
  have h₁ := (phase_derivative hs z j).1
  have h₂ : dir z (realPart (T j)) x =
      fderiv ℝ (paired D m (angles T)) x z (ordered d₀ (.inr j)) :=
    (phase_derivative hs z j).2
  simp only [h₁,h₂,hz,Pi.zero_apply,zero_mul,mul_zero,sub_zero]

include F in
theorem phase_twist (hx : x ∈ smoothOpen hr i) (hm : Represented m x)
    (h : Generated (N.value i) (measurements D m) T A x) (j : I₀) {w : V}
    (hw : fderiv ℝ (paired D m (angles T)) x w = twist j) (v : V) :
    N.levi i x v w = fderiv ℝ (cuff D j ∘ m) x v := by
  have hs := phase_smooth F hm h
  rw [levi_generated hx h (fun k => (hm.cuff_regular F k).differentiableAt one_ne_zero)]
  have h₁ (k : I₀) : dir w (measurements D m k) x = 0 := by
    rw [(phase_derivative hs w k).1,hw,← split_length g n (twist j) k,split_twist_left]
  have h₂ (k : I₀) : dir w (realPart (T k)) x = if k = j then 1 else 0 := by
    change dir w (fun z => angles T z k) x = _
    rw [(phase_derivative hs w k).2,hw,← split_twist g n (twist j) k,split_twist_right]
  simp only [h₁,h₂,zero_mul,sub_zero,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rfl

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
