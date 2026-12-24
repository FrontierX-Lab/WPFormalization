import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanJacobian

/-! Signed changes of variables on the cells of a cut polygon. -/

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


def signed (U : Set ℂ) (q : ℂ → ℂ) (σ : ℝ) : Prop :=
  MeasurableSet U ∧ MeasurableSet (q '' U) ∧ Set.InjOn q U ∧
  ∀ z ∈ U, DifferentiableAt ℝ q z ∧
    (fderiv ℝ q z).det = σ * |(fderiv ℝ q z).det|

def localMass (U : Set ℂ) (q : ℂ → ℂ) (w : ℂ → ℝ) : ℂ → ℝ :=
  U.indicator (w ∘ q)

def oriented (U : Set ℂ) (q : ℂ → ℂ) (σ : ℝ) : ℂ → ℝ :=
  (q '' U).indicator (fun _ => σ)

theorem transport {U : Set ℂ} {q : ℂ → ℂ} {σ : ℝ} (h : signed U q σ)
    {f g w : ℂ → ℝ} (hg : Integrable g)
    (he : ∀ z ∈ U, f z * w (q z) = (fderiv ℝ q z).det * g (q z)) :
    Integrable (fun z => f z * localMass U q w z) ∧
    Integrable (fun z => g z * oriented U q σ z) ∧
    (∫ z, f z * localMass U q w z) = ∫ z, g z * oriented U q σ z := by
  obtain ⟨hm,hn,hq,hd⟩ := h
  have hf (z) (hz : z ∈ U) := (hd z hz).1.hasFDerivAt.hasFDerivWithinAt (s := U)
  let G := fun z => σ * g z
  have hi : Integrable G := hg.const_mul σ
  let K (z) := |(fderiv ℝ q z).det| • G (q z)
  have hw : (fun z => f z * localMass U q w z) = U.indicator K := by
    funext z
    by_cases hz : z ∈ U
    · rw [localMass,indicator_of_mem hz,indicator_of_mem hz,Function.comp_apply,he _ hz,
        (hd _ hz).2]
      unfold K G
      rw [smul_eq_mul]
      ring
    simp [localMass,hz]
  have hv : (fun z => g z * oriented U q σ z) = (q '' U).indicator G := by
    funext z
    by_cases hz : z ∈ q '' U <;> simp [oriented,hz,G,mul_comm]
  rw [hw,hv,integrable_indicator_iff hm,integral_indicator hm,integral_indicator hn]
  exact ⟨(integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hm hf hq G).mp
    hi.integrableOn,hi.indicator hn,
    (integral_image_eq_integral_abs_det_fderiv_smul volume hm hf hq G).symm⟩

theorem mass_sum {ι : Type} [Fintype ι] (f : ℂ → ℝ) (m : ι → ℂ → ℝ) (r : ℂ → ℝ)
    (hi : ∀ i, Integrable (fun z => f z * m i z))
    (hm : ∀ᵐ z : ℂ, f z ≠ 0 → ∑ i, m i z = r z) :
    (∫ z, f z * r z) = ∑ i, ∫ z, f z * m i z := by
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  apply integral_congr_ae
  filter_upwards [hm] with z hz
  rw [← Finset.mul_sum]
  by_cases h : f z = 0
  · rw [h,zero_mul,zero_mul]
  rw [hz h]

theorem transfer {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
    (f : κ → ℂ → ℝ) (g : ι → ℂ → ℝ) (c : κ → ℝ) (s : ℝ)
    (m n : κ → ι → τ → ℂ → ℝ)
    (h : ∀ k i a,
      Integrable (fun z => f k z * m k i a z) ∧
      Integrable (fun z => g i z * n k i a z) ∧
      (∫ z, f k z * m k i a z) = ∫ z, g i z * n k i a z)
    (hs : ∀ k, ∀ᵐ z : ℂ, f k z ≠ 0 →
      ∑ i, ∑ a, m k i a z = domain.indicator (fun _ => (1 : ℝ)) z)
    (ht : ∀ i, ∀ᵐ z : ℂ, g i z ≠ 0 → ∑ k, ∑ a, c k * n k i a z = s) :
    ∑ k, c k * (∫ z, domain.indicator (f k) z) = s * ∑ i, ∫ z, g i z := by
  let r := domain.indicator (fun _ => (1 : ℝ))
  have left (k : κ) : (∫ z, domain.indicator (f k) z) =
      ∑ i, ∑ a, ∫ z, f k z * m k i a z := by
    have he : domain.indicator (f k) = fun z => f k z * r z := by
      funext z
      by_cases hz : z ∈ domain <;> simp [r,hz]
    rw [he,mass_sum _ (fun p : ι × τ => m k p.1 p.2) _ (fun p => (h k p.1 p.2).1),
      Fintype.sum_prod_type]
    filter_upwards [hs k] with z hz hne
    rw [Fintype.sum_prod_type]
    exact hz hne
  have right (i : ι) : s * (∫ z, g i z) =
      ∑ k, ∑ a, c k * ∫ z, g i z * n k i a z := by
    have hh (p : κ × τ) (z : ℂ) :
        g i z * (c p.1 * n p.1 i p.2 z) = c p.1 * (g i z * n p.1 i p.2 z) :=
      mul_left_comm _ _ _
    have hi (p : κ × τ) : Integrable (fun z => g i z * (c p.1 * n p.1 i p.2 z)) := by
      simp_rw [hh p]
      exact (h p.1 i p.2).2.1.const_mul _
    have he := mass_sum (g i) (fun p : κ × τ => fun z => c p.1 * n p.1 i p.2 z)
      (fun _ => s) hi (by
        filter_upwards [ht i] with z hz hne
        rw [Fintype.sum_prod_type]
        exact hz hne)
    simp_rw [hh,integral_const_mul,Fintype.sum_prod_type,integral_mul_const] at he
    rw [mul_comm]
    exact he
  simp_rw [left,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [right]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ =>
    congrArg (c k * ·) (h k i a).2.2

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
