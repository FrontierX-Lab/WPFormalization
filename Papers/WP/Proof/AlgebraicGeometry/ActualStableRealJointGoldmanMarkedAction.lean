import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanActionAtlas

/-! Actual relative twists and physical approximation from local actions on the doubled charts. -/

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


theorem atlas_relative (h : ActionAtlas hr F J H)
    (hp : ∀ i, ∀ x ∈ smoothOpen hr i, StrictCap (corrected hr J H i) x)
    (hx : x ∈ smoothOpen hr i) :
    ∃ u : V → Raw,
      J.proj ((domains hr).curve i (c₀ x)) hx.2 = forgetMarking P L (toMarkedClass (u x)) ∧
      ∀ a : M.geometricAut, let v := Goldman.moved C a u
      ∃ hu : Regular v x, ∀ j : I₀,
      ∃ γ : ℝ → V, γ 0 = x ∧ ContDiffAt ℝ 1 γ 0 ∧
        (∀ᶠ t in 𝓝 0, Moves D j (toMarkedClass (v x)) (toMarkedClass (v (γ t))) t) ∧
        ∀ (R : Cut D j), (∀ g ∈ ends R, Peripheral P g) → ∀ w,
          let t := deriv γ 0
          ∃ I K, Caps (v x) (velocity hu w) R (segment (velocity hu w)) I ∧
            Caps (v x) (velocity hu t) R (segment (velocity hu t)) K ∧
            (actionScalar F h).levi i x w t = capped R
              (simplex (v x) (velocity hu w)) (simplex (v x) (velocity hu t)) I K := by
  obtain ⟨v,hv,ha⟩ := corrected_atlas F h hx
  obtain ⟨hv',_,hq⟩ := hv.self_of_nhds
  refine ⟨v,hq,fun a => ?_⟩
  have ht := (ha (mappingClassOf P M a)).self_of_nhds
  have he : BorderedWP.move P L C (mappingClassOf P M a) ∘ BorderedWP.toMarkedClass ∘ v =
      BorderedWP.toMarkedClass ∘ Goldman.moved C a v :=
    funext fun z => C.on_representatives a (v z)
  rw [he] at ht
  obtain ⟨T,A,hg,hθ⟩ := ht
  have hh := regular_moved C a hv'
  have hpos : (actionScalar F h).Positive i x := positive_of_cap hx (hp i x hx)
  exact ⟨hh,relative_generated F hx hh hpos hg hθ⟩

def ActionComparison (hr : 2 < 2 * g + n) (L : Fin n → ℝ) (hL : ∀ k, 0 ≤ L k) : Prop :=
  let P := actualWPPeripheral g n hr
  let M := actualGeometricMarkingGroup P
  let C := BorderedWP.actualBorderedInversePrecompositionAction P L M
  let F := actualWPStableFN g n hr L hL
  ∃ (J : Identification g C) (H : BorderedWP.Moduli P L → ℝ),
    ActionAtlas hr F J H ∧
    (∀ i, ∀ x ∈ smoothOpen hr i, StrictCap (corrected hr J H i) x) ∧
      ∀ i, ∀ p ∈ (charts hr).C.chart i, p ∉ smoothOpen hr i →
        ModerateValues hr i p (corrected hr J H i)

theorem holonomy_of_action {hL : ∀ k, 0 ≤ L k} (h : ActionComparison hr L hL) :
    HolonomyComparison hr L := by
  obtain ⟨J,H,ha,hp,hb⟩ := h
  let F := actualWPStableFN g n hr L hL
  let N := actionScalar F ha
  have hs (i) (x) (hx : x ∈ smoothOpen hr i) : N.Positive i x := positive_of_cap hx (hp i x hx)
  exact ⟨J,N,action_chart F ha hp,hs,fun i p hq hn =>
    controlled_of_values (hs i) (hb i p hq hn)⟩

theorem positive_action (h : ∀ (g n : ℕ) (L : Fin n → ℝ) (hs : WP.Stable g n)
    (hL : ∀ i, 0 ≤ L i), 0 < WP.dimension g n → ActionComparison hs L hL) :
    PositiveApproximation :=
  positive_holonomy fun g n L hs hL hd => holonomy_of_action (h g n L hs hL hd)

theorem positive_closed_and_marked
    (closed : ∀ (g : ℕ) (hs : WP.Stable g 0), 0 < WP.dimension g 0 → TestedComparison hs)
    (marked : ∀ (g n : ℕ) (L : Fin (n + 1) → ℝ) (hs : WP.Stable g (n + 1))
      (hL : ∀ i, 0 ≤ L i), 0 < WP.dimension g (n + 1) → ActionComparison hs L hL) :
    PositiveApproximation := by
  apply positive_holonomy
  intro g n L hs hL hd
  cases n with
  | zero =>
    apply holonomy_of_goldman hs L hL
    rw [show L = (fun _ => 0) from funext (fun i => Fin.elim0 i)]
    exact goldman_of_test hd (closed g hs hd)
  | succ n => exact holonomy_of_action (marked g n L hs hL hd)

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
