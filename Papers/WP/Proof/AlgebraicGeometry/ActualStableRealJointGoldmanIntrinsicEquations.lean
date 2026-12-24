import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanIntrinsicReadout

/-! Solve the twist equations in fixed entry coordinates on marked classes. -/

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


open scoped ComplexConjugate
variable {a b : Fin (WP.dimension g n) → Pair P L}


theorem intrinsic_equations (hx : x ∈ smoothOpen hr i) {f : V → ℝ}
    (h : IntrinsicReadout F f m x) (he : N.value i =ᶠ[𝓝 x] f) :
    N.Positive i x ∧ N.TwistEquations i x (coords (intrinsicFN F) ∘ m) := by
  obtain ⟨T,ht,ha⟩ := intrinsic_readout F h
  obtain ⟨hl,hs⟩ := measurements_regular ht
  have hg' := real_congr ht he
  have hd := paired_regular m (angles T) x hl hs
  have hv : coords (intrinsicFN F) ∘ m =ᶠ[𝓝 x] paired D m (angles T) := by
    filter_upwards [ha] with z hz
    rw [paired,hz]
    change (split g n).symm ((F.chart (m z)).val.1,_) =
      (split g n).symm (waist D (m z),_)
    rw [waist_chart F]
    rfl
  have hm : RealPeriods (measurements D m) (fun j z => angles T z j) x := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hz⟩ := ht
    exact hz.self_of_nhds.1
  have hi := measured_rank hd hm
  have hf (k) : DifferentiableAt ℝ (cuff D k ∘ m) x := (hl k).differentiableAt one_ne_zero
  refine ⟨real_positive hx hg' hf,hd.congr_of_eventuallyEq hv,fun j => ?_⟩
  let e := LinearEquiv.ofInjectiveEndo (fderiv ℝ (paired D m (angles T)) x).toLinearMap hi
  obtain ⟨w,hw⟩ := e.surjective (twist j)
  change fderiv ℝ (paired D m (angles T)) x w = twist j at hw
  rw [hv.fderiv_eq]
  refine ⟨w,1,one_mul _,hw,fun v => ?_⟩
  obtain ⟨A,hg⟩ := generated_of_readout (real_readout hg').1
  rw [levi_generated hx hg hf,one_mul]
  have h₁ (k : I₀) : dir w (measurements D m k) x = 0 := by
    rw [(phase_derivative hd w k).1,hw,← split_length g n (twist j) k,split_twist_left]
  have h₂ (k : I₀) : dir w (realPart (T k)) x = if k = j then 1 else 0 := by
    change dir w (fun z => angles T z k) x = _
    rw [(phase_derivative hd w k).2,hw,← split_twist g n (twist j) k,split_twist_right]
  simp only [h₁,h₂,zero_mul,sub_zero,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]
  rw [(phase_derivative hd v j).1,split_length]

def IntrinsicAtlas (hr : 2 < 2 * g + n) (F : ClassicalFNCoordinates D L)
    (J : Identification g C) (w : Index (families hr) → V → ℝ) : Prop :=
  ∀ i, ∀ y ∈ smoothOpen hr i, ∃ m : V → X₀,
    (∀ᶠ z in 𝓝 y, ∃ h, J.proj ((domains hr).curve i (c₀ z)) h =
      forgetMarking P L (m z)) ∧
      ∀ b : MappingClass P M, ∀ᶠ z in 𝓝 y,
        IntrinsicReadout F (w i) (BorderedWP.move P L C b ∘ m) z

theorem intrinsic_identity {f : V → ℝ}
    (h : ∀ b : MappingClass P M, ∀ᶠ z in 𝓝 x,
      IntrinsicReadout F f (BorderedWP.move P L C b ∘ m) z) :
    IntrinsicReadout F f m x := by
  let _ := C.action
  have he : BorderedWP.move P L C 1 ∘ m = m := funext fun _ => one_smul _ _
  have hh := (h 1).self_of_nhds
  rwa [he] at hh

theorem intrinsic_smooth_weight {f : V → ℝ} (h : IntrinsicReadout F f m x) :
    ContDiffAt ℝ ∞ f x := by
  obtain ⟨T,ht,_⟩ := intrinsic_readout F h
  obtain ⟨A,hg⟩ := generated_of_readout (real_readout ht).1
  exact generated_smooth hg


theorem intrinsic_potentials {w : Idx → V → ℝ} (ha : IntrinsicAtlas hr F J w)
    (hw : InvariantDifference hr L w) :
    ∃ N : Scalar hr L, J.ByPotentials hr (intrinsicFN F) N ∧
      (∀ i, ∀ y ∈ smoothOpen hr i, N.Positive i y) ∧
      ∀ i, ∀ y ∈ smoothOpen hr i, N.value i y = w i y := by
  obtain ⟨H,hH,_⟩ := descend_weight J hw
  have he (i) (y) (hy : y ∈ smoothOpen hr i) : corrected hr J H i =ᶠ[𝓝 y] w i :=
    ((smooth_open hr i).eventually_mem hy).mono fun _ hz => hH i _ hz
  let N : Scalar hr L :=
    { value := corrected hr J H
      transform := corrected_jump J H
      smooth := by
        intro i y hy
        obtain ⟨v,_,hv⟩ := ha i y hy
        exact (intrinsic_smooth_weight F (intrinsic_identity F hv)).congr_of_eventuallyEq
          (he i y hy) }
  refine ⟨N,?_,?_,hH⟩
  · intro i y hy
    obtain ⟨v,hv,hb⟩ := ha i y hy
    refine ⟨v,intrinsic_continuous F (intrinsic_identity F hb),hv,fun b => ?_⟩
    filter_upwards [hb b,(smooth_open hr i).eventually_mem hy] with z hz hs
    exact (intrinsic_equations F (N := N) hs hz (he i z hs)).2
  intro i y hy
  obtain ⟨v,_,hb⟩ := ha i y hy
  exact (intrinsic_equations F (N := N) hy (intrinsic_identity F hb) (he i y hy)).1

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
