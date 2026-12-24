import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanBarRecut

/-! Identify individual capped integrals via rotation and compatible cuts. -/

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


variable {j : Fin (WP.dimension g n)}


local notation "rot" => SmoothCurves.rotation d₀

theorem compatible_integral (hu : Regular u x) (hx : x ∈ smoothOpen hr i)
    {f : V → ℝ} (h : RatioReadout F f (Z₀) x) (he : N.value i =ᶠ[𝓝 x] f)
    (R : Cut D j) (hp : ∀ g ∈ ends R, Peripheral P g)
    (cuts : ∀ k, Cut D k) (hc : ∀ k, Recut R (cuts k))
    (hrot : ∀ v w, surfaceFunctional hu R hp (rot v) (rot w) =
      surfaceFunctional hu R hp v w) {v w : V} {I K : Word → Square → Mat}
    (hi : Caps (u x) (velocity hu v) R (segment (velocity hu v)) I)
    (hk : Caps (u x) (velocity hu w) R (segment (velocity hu w)) K) :
    capped R (simplex (u x) (velocity hu v)) (simplex (u x) (velocity hu w)) I K =
      N.levi i x v w := by
  obtain ⟨h₁,h₂⟩ := ratio_equations F hx h he
  obtain ⟨A,hA,_⟩ := N.regular i hx _ h₁ h₂
  apply (error_integral hu hx R hp hi hk).mp
  apply rotation_unique hx h₁ A (twist_contraction F hx h he A hA)
  · intro y k
    have hs (g) (hg : g ∈ ends (cuts k)) := hp g ((hc k).1.mem_iff.mpr hg)
    rw [error_apply,recut_surface hu (hc k) hp hs]
    exact twist_in_kernel F hu hx h he A hA (cuts k) hs y
  intro y z
  rw [error_apply,error_apply,hrot,N.levi_rotate i hx]


theorem full_integral (hu : Regular u x) (hx : x ∈ smoothOpen hr i)
    {f : V → ℝ} (h : RatioReadout F f (Z₀) x) (he : N.value i =ᶠ[𝓝 x] f)
    (R : Cut D j) (hp : ∀ g ∈ ends R, Peripheral P g)
    (hc : d₀ = 1 ∨ ((∃ cuts : ∀ k, Cut D k, ∀ k, Recut R (cuts k)) ∧
      ∀ v w, surfaceFunctional hu R hp (rot v) (rot w) = surfaceFunctional hu R hp v w))
    (v w : V) :
    ∃ I K, Caps (u x) (velocity hu v) R (segment (velocity hu v)) I ∧
      Caps (u x) (velocity hu w) R (segment (velocity hu w)) K ∧
      capped R (simplex (u x) (velocity hu v)) (simplex (u x) (velocity hu w)) I K =
        N.levi i x v w := by
  obtain ⟨I,hi⟩ := peripheral_caps hu R hp v
  obtain ⟨K,hk⟩ := peripheral_caps hu R hp w
  refine ⟨I,K,hi,hk,?_⟩
  rcases hc with hd|⟨⟨cuts,ht⟩,hr'⟩
  · exact single_integral F hu hx hd h he R hp hi hk
  exact compatible_integral F hu hx h he R hp cuts ht hr' hi hk

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
