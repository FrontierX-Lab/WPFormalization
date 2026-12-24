import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanAxisProbes

/-! Convert adjacent chamber words into probes equivariant for every physical twist. -/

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


open WP.V5.Local.CoreCover WP.V5.RootedHolonomy.PositiveFrame
open scoped UpperHalfPlane Pointwise


def AdjacentWords (D : ReferencePants G P g) : Prop :=
  ∀ j, ∃ v w : Deck G.val,
    v ∈ componentStabilizer (D.axis j) (D.sides j).left ∧
    w ∈ componentStabilizer (D.axis j) (D.sides j).right ∧
    ¬ Commute (D.axis j).deck v ∧ ¬ Commute (D.axis j).deck w ∧
    ∀ i, i ≠ j → ∃ γ : Deck G.val,
      (∀ u ∈ ({(D.axis j).deck,v,w} : Set (Deck G.val)),
        γ * u * γ⁻¹ ∈ componentStabilizer (D.axis i) (D.sides i).left) ∨
      (∀ u ∈ ({(D.axis j).deck,v,w} : Set (Deck G.val)),
        γ * u * γ⁻¹ ∈ componentStabilizer (D.axis i) (D.sides i).right)

theorem conjugate_triple (K : Subgroup (Deck G.val)) {a v w γ : Deck G.val}
    (h : ∀ u ∈ ({a,v,w} : Set (Deck G.val)), γ * u * γ⁻¹ ∈ K) :
    ∀ u ∈ ({a,v * a * v⁻¹,w * a * w⁻¹} : Set (Deck G.val)), γ * u * γ⁻¹ ∈ K := by
  have ha := h a (by simp)
  have hd (t : Deck G.val) (ht : γ * t * γ⁻¹ ∈ K) :
      γ * (t * a * t⁻¹) * γ⁻¹ ∈ K := by
    have he := K.mul_mem (K.mul_mem ht ha) (K.inv_mem ht)
    convert he using 1
    group
  intro u hu
  simp only [mem_insert_iff,mem_singleton_iff] at hu
  rcases hu with h₁|h₁|h₁ <;> subst u
  · exact ha
  · exact hd v (h v (by simp))
  exact hd w (h w (by simp))


include F in
theorem probes_of_adjacent (h : AdjacentWords D) :
    ∃ a b : I₀ → Pair P L, ∀ j, Around D j (a j) (b j) := by
  have he (j : I₀) : ∃ Q R : Pair P L, Around D j Q R := by
    obtain ⟨v,w,hv,hw,hv',hw',hs⟩ := h j
    have hd : straddles D j v w := ⟨hv,hw,hv',hw'⟩
    refine ⟨_,_,opposite_pair F hd,?_⟩
    intro k hk
    obtain ⟨γ,hγ⟩ := hs k hk
    refine ⟨γ,?_⟩
    rcases hγ with hl|hr
    · exact Or.inl (conjugate_triple _ hl)
    exact Or.inr (conjugate_triple _ hr)
  choose a b hab using he
  exact ⟨a,b,hab⟩

theorem axial_coordinates (h : AdjacentWords D) :
    ∃ a b : I₀ → Pair P L,
      (∀ j q, axisSquare (a j) q = Real.exp (cuff D j q)) ∧
      (∀ j q, 0 < upperSquare (a j) (b j) q) ∧
      (∀ j q s, axialDistance (a j) (b j) (shift F q s) =
        axialDistance (a j) (b j) q + s j) ∧
      ∀ (m : V → X₀) (x : V), Aligned F m
        (fun y j => axialDistance (a j) (b j) (m y)) x := by
  obtain ⟨a,b,h⟩ := probes_of_adjacent F h
  exact ⟨a,b,fun j => axis_exp F (h j).1.2.1,fun j => upper_square_pos (h j).1.1,
    fun j q => distance_shift F q (h j),fun _ _ =>
      aligned_of_words F h (Eventually.of_forall fun _ _ => rfl)⟩

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
