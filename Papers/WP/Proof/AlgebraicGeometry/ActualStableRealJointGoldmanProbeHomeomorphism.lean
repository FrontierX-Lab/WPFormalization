import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanProbeAtlas

/-! Construct a classical Fenchel–Nielsen chart with normalized projective matrix entries. -/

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


def axialChart (a b : I₀ → Pair P L) (q : X₀) : PositiveFNDomain g n :=
  ⟨((F.chart q).val.1,axialList a b q),(F.chart q).property⟩

def axialInverse (a b : I₀ → Pair P L) (z : PositiveFNDomain g n) :=
  shift F (F.chart.symm z) (z.val.2 - axialList a b (F.chart.symm z))

theorem chart_inverse (h : ∀ j, Around D j (a j) (b j)) :
    Function.RightInverse (axialInverse F a b) (axialChart F a b) := by
  intro z
  apply Subtype.ext
  apply Prod.ext
  · change (F.chart (shift F (F.chart.symm z) _)).val.1 = z.val.1
    rw [shift_chart,Homeomorph.apply_symm_apply]
  change axialList a b (shift F (F.chart.symm z) _) = z.val.2
  rw [angular_shift F h]
  exact add_sub_cancel _ _

theorem chart_injective (h : ∀ j, Around D j (a j) (b j)) :
    Function.Injective (axialChart F a b) := by
  intro q r he
  have hw (x : X₀) : probe D a b x = (split g n).symm (axialChart F a b x).val := by
    rw [probe,waist_chart F]
    rfl
  apply probe_injective F h
  rw [hw,hw,he]

def axialHomeo (h : ∀ j, Around D j (a j) (b j)) (hc : Continuous (axialList a b)) :
    X₀ ≃ₜ PositiveFNDomain g n where
  toFun := axialChart F a b
  invFun := axialInverse F a b
  left_inv q := chart_injective F h (chart_inverse F h (axialChart F a b q))
  right_inv := chart_inverse F h
  continuous_toFun := (((continuous_subtype_val.comp F.chart.continuous).fst.prodMk
    hc).subtype_mk _)
  continuous_invFun := (shift_cont F).comp (F.chart.symm.continuous.prodMk
    (continuous_subtype_val.snd.sub (hc.comp F.chart.symm.continuous)))


include F in
theorem angular_twist (h : ∀ j, Around D j (a j) (b j)) (u v : Raw) (j : I₀) (t : ℝ)
    (ht : BorderedWP.PhysicalTwistRelation D j u v t) :
    axialList a b (toMarkedClass v) =
      fun k => axialList a b (toMarkedClass u) k + if k = j then t else 0 := by
  have he : v = Holonomy.turn F u j t :=
    (F.physicalTwists u j t).unique ht (turn_eq F u j t)
  have hs := turn_step F j t (shift_zero F (toMarkedClass u)).symm
  rw [he,hs,angular_shift F h]
  funext k
  by_cases hk : k = j
  · simp [hk]
  simp [hk]

def axialFN (h : ∀ j, Around D j (a j) (b j)) (hc : Continuous (axialList a b)) :
    ClassicalFNCoordinates D L where
  physicalTwists := F.physicalTwists
  chart := axialHomeo F h hc
  actualLength := F.actualLength
  actualTwist u v j t ht := by
    have h₁ := congrArg Prod.fst (F.actualTwist u v j t ht)
    apply Prod.ext
    · exact h₁
    exact angular_twist F h u v j t ht

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
