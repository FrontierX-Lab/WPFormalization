import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanSupport

/-! A full rank length spectrum and its change of representatives. -/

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


def spectrum (a : Word) : X₀ → ℝ :=
  Quot.lift (fun ρ : Raw => physicalLength (ρ.val.hom a)) (by
    intro ρ σ h
    obtain ⟨q,hq⟩ := h
    rw [hq]
    exact (by simpa only [inv_inv] using
      (CoreMarking.physicalLength_conjugate (ρ.val.hom a) q⁻¹).symm))

def hyperbolicWord (a : Word) : X₀ → Prop :=
  Quot.lift (fun ρ : Raw => IsAxial (ρ.val.hom a)) (by
    intro ρ σ h
    obtain ⟨q,hq⟩ := h
    apply propext
    constructor
    · intro h
      rw [hq]
      simpa only [inv_inv] using SupportConjugation.isAxial_conjugate q⁻¹ _ h
    intro h
    have ht := SupportConjugation.isAxial_conjugate q _ h
    rwa [hq,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,mul_assoc,mul_inv_cancel,
      mul_one] at ht)

def samples (a : Slots → Word) (r : X₀) : V := fun j => spectrum (a j) r

theorem samples_smooth {v : V → X₀} (hv : Represented v x) (a : Slots → Word)
    (ha : ∀ j, hyperbolicWord (a j) (v x)) :
    ContDiffAt ℝ 1 (samples a ∘ v : V → V) x := by
  obtain ⟨r,hr,he⟩ := hv
  apply contDiffAt_pi.mpr
  intro j
  have hh := ha j
  rw [← he.self_of_nhds] at hh
  apply ((hr _).length hh).congr_of_eventuallyEq
  filter_upwards [he] with z hz
  rw [Function.comp_apply,← hz]
  rfl

theorem local_inverse_rank {f : V → V} (h : ContDiffAt ℝ 1 f x)
    (hf : Function.Injective (fderiv ℝ f x)) :
    ∃ b : V → V, ContDiffAt ℝ 1 b (f x) ∧ (∀ᶠ z in 𝓝 x, b (f z) = z) ∧
      ∀ᶠ w in 𝓝 (f x), f (b w) = w := by
  let A := (LinearEquiv.ofInjectiveEndo (fderiv ℝ f x).toLinearMap hf).toContinuousLinearEquiv
  have ha : HasFDerivAt f A.toContinuousLinearMap x :=
    (h.differentiableAt one_ne_zero).hasFDerivAt
  have hs := h.hasStrictFDerivAt' ha one_ne_zero
  exact ⟨h.localInverse ha one_ne_zero,h.to_localInverse ha one_ne_zero,
    hs.eventually_left_inverse,hs.eventually_right_inverse⟩

def TestCurves (D : ReferencePants G P g) (u : V → Raw) (x : V) : Prop :=
  ∃ a : Slots → Word, (∀ j, a (ordered d₀ (.inl j)) = (D.axis j).deck) ∧
    (∀ j, IsAxial ((u x).val.hom (a j))) ∧ Function.Injective (fderiv ℝ (lengths u a) x)

theorem represented_raw (hu : Regular u x) : Represented (Z₀) x :=
  ⟨u,hu,Eventually.of_forall fun _ => rfl⟩

theorem test_inverse (hu : Regular u x) {a : Slots → Word}
    (ha : ∀ j, IsAxial ((u x).val.hom (a j)))
    (hd : Function.Injective (fderiv ℝ (lengths u a) x)) :
    ∃ b : V → V, ContDiffAt ℝ 1 b (lengths u a x) ∧
      (∀ᶠ z in 𝓝 x, b (lengths u a z) = z) ∧
      ∀ᶠ w in 𝓝 (lengths u a x), lengths u a (b w) = w := by
  exact local_inverse_rank (f := lengths u a)
    (samples_smooth (represented_raw hu) a ha) hd

theorem lengthChart_of_test (hu : Regular u x) (h : TestCurves D u x) : LengthChart u x := by
  obtain ⟨a,_,ha,hd⟩ := h
  obtain ⟨b,hb,he,_⟩ := test_inverse hu ha hd
  have hh (j : Slots) : ∃ A, NormalizesImageAxis (u x).val (a j) A := by
    obtain ⟨q,_,hq⟩ := (hu _).frame (ha j)
    exact ⟨q x,hq.self_of_nhds⟩
  choose A hA using hh
  exact ⟨_,a,A,b,hA,hb.differentiableAt one_ne_zero,he⟩

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
