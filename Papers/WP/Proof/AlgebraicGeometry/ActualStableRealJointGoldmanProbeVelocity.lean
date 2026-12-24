import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanFilterVelocity

/-! Five explicit pairs of squared word traces give the derivative of each probe. -/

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

open scoped MatrixGroups UpperHalfPlane ComplexConjugate Real
open WP.V5.Local.BasedCarrier WP.V5.Local.BorderedWP.TraceCoordinates
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open Function.Periodic
local notation "I₀" => Complex.I
local notation "SL₂" => SL(2, ℝ)

open SmoothCurves WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Uniqueness WP.Geometry.HyperbolicCollar
open WP.V5.Stage1.MarkedPantsFamilyProposal WP.V5.Task2.CriticalMoving
open WP.V5.Spectral.ParabolicPairProof
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E}
    {v : E → BorderedWP.MarkedRepresentation P L}

local notation "e₀" => horizontal (WP.dimension g n)
local notation "r₀" => SmoothCurves.rotation (WP.dimension g n) (horizontal (WP.dimension g n))

def wordArea (D : ReferencePants G P g) (u : V → Raw) (x : V) (j : Fin d₀)
    (b : Word) : ℝ :=
  let A := fderiv ℝ (waistRead D j ∘ u) x
  let B := fderiv ℝ (fun z => traceSquare ((u z).val.hom b)) x
  A e₀ * B r₀ - A r₀ * B e₀

def wordFilter (D : ReferencePants G P g) (u : V → Raw) (x : V) (j : Fin d₀)
    (b c : Word) : ℝ :=
  let q := Real.exp (cuff D j (toMarkedClass (u x)))
  let a := (D.axis j).deck
  traceFilter q (fun k => (q ^ k) ^ 2 * wordArea D u x j (b * (a ^ k * c * (a ^ k)⁻¹)))

include F in
theorem probe_velocity (h : SmoothTraces u x) (j : Fin d₀) (b c : Word) :
    fderiv ℝ (fun z => traceProbe (cuff D j (toMarkedClass (u z))) (D.axis j).deck b c
      (u z)) x (waistHamilton D u x j) = wordFilter D u x j b c := by
  let l := cuff D j ∘ (Z₀)
  let q := Real.exp ∘ l
  let w := waistHamilton D u x j
  let a := (D.axis j).deck
  let d (k : ℕ) := b * (a ^ k * c * (a ^ k)⁻¹)
  let t z k := traceSquare ((u z).val.hom (d k))
  let s z k := (q z ^ k) ^ 2 * t z k
  have hl : ContDiffAt ℝ 1 l x := length_smooth_traces F h j
  have hq : ContDiffAt ℝ 1 q x := hl.exp
  have hw : fderiv ℝ q x w = 0 := by
    rw [show q = Real.exp ∘ l from rfl,
      ((Real.hasDerivAt_exp (l x)).comp_hasFDerivAt x
        (hl.differentiableAt one_ne_zero).hasFDerivAt).fderiv]
    have hn : fderiv ℝ l x w = 0 := fixed_waist F h j
    simp [hn]
  have ht (k) : ContDiffAt ℝ 1 (fun z => t z k) x := h (d k)
  have hs (k) : ContDiffAt ℝ 1 (fun z => s z k) x := ((hq.pow k).pow 2).mul (ht k)
  have he (z) : traceProbe (l z) a b c (u z) = traceFilter (q z) (s z) := by
    apply congrArg (traceFilter _)
    funext k
    simp only [probeSequence, s, q, Function.comp_apply, t, d, map_mul, map_pow, map_inv]
  change fderiv ℝ (fun z => traceProbe (l z) a b c (u z)) x w = _
  simp only [he]
  rw [filter_velocity hq hs hw]
  apply congrArg (traceFilter _)
  funext k
  rw [show fderiv ℝ (fun z => s z k) x w =
    (q x ^ k) ^ 2 * fderiv ℝ (fun z => t z k) x w from weighted_velocity hq (ht k) hw k]
  simp only [wordArea, w, waistHamilton, map_sub, map_smul, smul_eq_mul]
  rfl

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
