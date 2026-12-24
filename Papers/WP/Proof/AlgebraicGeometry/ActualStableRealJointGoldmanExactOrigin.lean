import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanIntegralOrigin

/-! Generating functions of the lengths leave the relative integral unchanged. -/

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


def basisLength (j : Fin (pantsDimension g n)) : L₀ := Pi.single j 1

theorem sum_length (v : L₀) : (∑ k, v k • basisLength k) = v := by
  funext i
  simp [basisLength,Finset.sum_apply,Pi.single_apply]

include F in
theorem length_component (hu : Regular u x) (v : V) (j : I₀) :
    fderiv ℝ (waist D ∘ (Z₀)) x v j = fderiv ℝ (cuff D j ∘ (Z₀)) x v := by
  let p : L₀ →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have h := p.hasFDerivAt.comp x ((waist_smooth F hu).differentiableAt one_ne_zero).hasFDerivAt
  exact congrArg (fun e : V →L[ℝ] ℝ => e v) h.fderiv.symm

theorem integral_exact_origin (B : ClassicalFNCoordinates D L) (hu : Regular u x)
    (cuts : ∀ j, Cut D j) (hp : ∀ j, ∀ g ∈ ends (cuts j), Peripheral P g)
    {Φ : L₀ → ℝ} (hs : ContDiffAt ℝ 2 Φ (waist D ((Z₀) x)))
    (ha : ∀ j, DifferentiableAt ℝ (fun z => raw F ((Z₀) z) j) x)
    (he : ∀ᶠ z in 𝓝 x, ∀ j, raw B ((Z₀) z) j =
      raw F ((Z₀) z) j + fderiv ℝ Φ (waist D ((Z₀) z)) (basisLength j))
    (v w : V) : integralForm B hu cuts hp v w = integralForm F hu cuts hp v w := by
  let l := waist D ∘ (Z₀)
  let S := fderiv ℝ (fderiv ℝ Φ) (l x)
  let A (i j : I₀) := S (basisLength j) (basisLength i)
  have hA (i j : I₀) : A i j = A j i :=
    hs.isSymmSndFDerivAt (by norm_num) (basisLength j) (basisLength i)
  apply integral_origin F B hu cuts hp hA _ v w
  intro z j
  let K := ContinuousLinearMap.apply ℝ ℝ (basisLength j)
  have hl := ((waist_smooth F hu).differentiableAt one_ne_zero).hasFDerivAt
  have hf := (hs.fderiv_right (show 1 + 1 ≤ 2 by norm_num)).differentiableAt one_ne_zero
  have hq := K.hasFDerivAt.comp x (hf.hasFDerivAt.comp x hl)
  have hr := (ha j).hasFDerivAt.add hq
  have hv := hr.congr_of_eventuallyEq (show (fun y => raw B ((Z₀) y) j) =ᶠ[𝓝 x] _
    from he.mono fun _ hy => hy j)
  rw [angleVelocity,dir,hv.fderiv,_root_.add_apply]
  congr 1
  change S (fderiv ℝ l x z) (basisLength j) = _
  rw [← sum_length (fderiv ℝ l x z),map_sum,_root_.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul,_root_.smul_apply,smul_eq_mul,mul_comm,← length_component F hu]


theorem calibrated_exact (B : ClassicalFNCoordinates D L) (hu : Regular u x)
    (hx : x ∈ smoothOpen hr i) {f : V → ℝ} (h : RatioReadout F f (Z₀) x)
    (he : N.value i =ᶠ[𝓝 x] f) (cuts : ∀ j, Cut D j)
    (hp : ∀ j, ∀ g ∈ ends (cuts j), Peripheral P g) {Φ : L₀ → ℝ}
    (hs : ContDiffAt ℝ 2 Φ (waist D ((Z₀) x)))
    (hd : ∀ᶠ z in 𝓝 x, ∀ j, raw B ((Z₀) z) j =
      raw F ((Z₀) z) j + fderiv ℝ Φ (waist D ((Z₀) z)) (basisLength j))
    (v w : V) : integralForm B hu cuts hp v w = N.levi i x v w := by
  obtain ⟨T,ht,ha⟩ := calibrated_readout F h
  have hc := (measurements_regular ht).2.congr_of_eventuallyEq ha.symm
  have hf (j : I₀) : DifferentiableAt ℝ (fun z => raw F ((Z₀) z) j) x :=
    (contDiffAt_pi.mp hc j).differentiableAt one_ne_zero
  rw [integral_exact_origin F B hu cuts hp hs hf hd]
  exact integral_levi F hu hx h he cuts hp v w

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
