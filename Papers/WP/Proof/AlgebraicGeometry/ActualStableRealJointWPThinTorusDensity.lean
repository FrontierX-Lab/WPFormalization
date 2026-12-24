import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinTorusFrame

/-! Exact determinant for all active turns on the actual marked surface. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

open WP.Geometry.Cohomology Filter
open scoped _root_.Topology ContDiff

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource


open Physical Physical.Surgery
namespace Torus
open WP.V5.Local.BorderedWP
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Holonomy.Goldman.Periods Origin Origin.Observation
open scoped UpperHalfPlane MatrixGroups
open ComplexEtale.Forget
open Collision
open Surface.Realizable ShortExit
open WP.Geometry.HyperbolicGaps.Normal.BasedPair WP.V5.Local.CoreMarking
variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "P₀" => actualWPPeripheral g n h
local notation "R₀" => actualWPReference g n h
local notation "X₀" => BorderedWP.MarkedClass (P₀) 0
local notation "I₀" => Fin (WP.dimension g n)
local notation "U₀" => BorderedWP.Moduli (P₀) 0
local notation "M₀" => actualGeometricMarkingGroup (P₀)
local notation "C₀" => actualBorderedInversePrecompositionAction (P₀) 0 M₀
local notation "B₀" => MappingClass (P₀) M₀
local notation "Raw" => BorderedWP.MarkedRepresentation (P₀) 0
local notation "V" => RealModel (WP.dimension g n)


open Holonomy

local notation "L₀" => I₀ → ℝ

local notation "d₀" => WP.dimension g n
open Boundary


variable {x : RealModel (WP.dimension g n)}
    {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass (actualWPPeripheral g n h) 0}
    {s : RealModel (WP.dimension g n) → BorderedWP.Moduli (actualWPPeripheral g n h) 0}
    {D : ReferencePants (actualWPReference g n h) (actualWPPeripheral g n h) g}
    {k : Fin (WP.dimension g n)}

variable {κ : Type} [Fintype κ] {p q : κ → Fin n}
    (A : ∀ i, TurnAtlas h (p i) (q i)) {Ω : Alt (WP.dimension g n) 2}

theorem density
    (hs : 2 < 2 * g + (n - 2))
    (hp : ∀ i, p i ≠ q i) (hd : ∀ i j, i ≠ j → p i ≠ p j ∧ p i ≠ q j)
    (hA : ∀ i, (A i).Transverse h)
    (hm : Represented m x) (he : ∀ᶠ y in 𝓝 x, s y = forgetMarking (P₀) 0 (m y))
    (hn : liouville Ω ≠ 0) (hr : AllRecharts h m x Ω)
    (ha : ∀ i, pairMoment (p i) (q i) (s x) < turnRadius ^ 2 / 2)
    (hb : ∀ i, pairMoment (p i) (q i) (s x) ≤ (1 / 8) ^ 2 / 2)
    (t z : κ → ℝ) :
    liouville (Ω + ∑ i, (t i • ((A i).forms s x).2 +
      realModelOneWedge (z i • fderiv ℝ (pairMoment (p i) (q i) ∘ s) x)
        ((A i).forms s x).1)) =
      (∏ i, (1 + z i)) * liouville (Ω + ∑ i, t i • ((A i).forms s x).2) := by
  obtain ⟨τ,hτ,hθ,hμ,hΩ,hH⟩ := frame h A hs hp hd hA hm he hn hr ha hb
  rw [Finset.sum_add_distrib,← add_assoc]
  refine joint_density _ τ _ _ hτ hθ hμ ?_ z Finset.univ
  intro i v
  rw [ContinuousAlternatingMap.add_apply,ContinuousAlternatingMap.sum_apply,hΩ]
  simp only [ContinuousAlternatingMap.smul_apply,hH,smul_zero,Finset.sum_const_zero,add_zero]

def shift {p q : Fin n} (B : TurnAtlas h p q) (a : ℝ) (s : V → U₀) (x : V) :=
  (a - pairMoment p q (s x)) • (B.forms s x).2 +
    realModelOneWedge ((-1 : ℝ) • fderiv ℝ (pairMoment p q ∘ s) x) (B.forms s x).1

theorem zero [Nonempty κ]
    (hs : 2 < 2 * g + (n - 2))
    (hp : ∀ i, p i ≠ q i) (hd : ∀ i j, i ≠ j → p i ≠ p j ∧ p i ≠ q j)
    (hA : ∀ i, (A i).Transverse h)
    (hm : Represented m x) (he : ∀ᶠ y in 𝓝 x, s y = forgetMarking (P₀) 0 (m y))
    (hn : liouville Ω ≠ 0) (hr : AllRecharts h m x Ω)
    (ha : ∀ i, pairMoment (p i) (q i) (s x) < turnRadius ^ 2 / 2)
    (hb : ∀ i, pairMoment (p i) (q i) (s x) ≤ (1 / 8) ^ 2 / 2) (a : κ → ℝ) :
    liouville (Ω + ∑ i, shift h (A i) (a i) s x) = 0 := by
  refine (density h A hs hp hd hA hm he hn hr ha hb
    (fun i => a i - pairMoment (p i) (q i) (s x)) (fun _ => -1)).trans ?_
  simp

end Torus

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
