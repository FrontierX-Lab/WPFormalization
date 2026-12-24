import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinTorusCompanion

/-! Actual cut forms are mutually horizontal and the joint Hamiltonians commute. -/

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

variable {κ : Type} [Finite κ] {p q : κ → Fin n}
    (A : ∀ i, TurnAtlas h (p i) (q i)) {Ω : Alt (WP.dimension g n) 2}

set_option maxHeartbeats 780000 in
-- Match the projection, the chosen FN chart and all marked secondary cuffs.
theorem frame (hs : 2 < 2 * g + (n - 2))
    (hp : ∀ i, p i ≠ q i) (hd : ∀ i j, i ≠ j → p i ≠ p j ∧ p i ≠ q j)
    (hA : ∀ i, (A i).Transverse h)
    (hm : Represented m x) (he : ∀ᶠ y in 𝓝 x, s y = forgetMarking (P₀) 0 (m y))
    (hn : liouville Ω ≠ 0) (hr : AllRecharts h m x Ω)
    (ha : ∀ i, pairMoment (p i) (q i) (s x) < turnRadius ^ 2 / 2)
    (hb : ∀ i, pairMoment (p i) (q i) (s x) ≤ (1 / 8) ^ 2 / 2) :
    ∃ τ : κ → V,
      (∀ i, ((A i).forms s x).1 ![τ i] = 1) ∧
      (∀ i j, i ≠ j → ((A i).forms s x).1 ![τ j] = 0) ∧
      (∀ i j, fderiv ℝ (pairMoment (p i) (q i) ∘ s) x (τ j) = 0) ∧
      (∀ i v, Ω ![τ i,v] = -fderiv ℝ (pairMoment (p i) (q i) ∘ s) x v) ∧
      ∀ i j v, ((A i).forms s x).2 ![τ j,v] = 0 := by
  have ha' (i) : Active h (p i) (q i) (m x) := by
    have hg := ha i
    rw [he.self_of_nhds] at hg
    exact hg
  obtain ⟨D,I,⟨F⟩,hI⟩ := short_frame h hs (m x) p q hp hd ha'
  obtain ⟨B,hc,hB⟩ := hr 1 D F
  have hv : move (P₀) 0 C₀ 1 ∘ m = m := funext fun _ => (C₀).action.one_smul _
  rw [hv] at hc hB
  choose τ u _ h₀ hu hT hz hw using fun i => lift_waist h B hc Ω hB hn (I i)
  have hself i := ((A i).forms_turn hs (hp i) hm he (ha' i)).2.2
    (τ i) (u i) (h₀ i) (hu i) (by
      filter_upwards [hT i] with t ht
      rw [ht,pairTurn_eq h hs B (hI i).1 _ (hI i).2])
  have ha₀ (i j : κ) (hij : i ≠ j) :
      ((A i).forms s x).1 ![τ j] = 0 ∧ ∀ v, ((A i).forms s x).2 ![τ j,v] = 0 := by
    let w : Outside.curves (P₀) (p i) (q i) :=
      ⟨_,companion h hs (hI j).1 (hp j) (hp i) (hd j i hij.symm).1 (hd j i hij.symm).2⟩
    have hl : (fun y => Outside.distance (m y) w.val) = cuff D (I j) ∘ m :=
      funext fun _ => Outside.distance_cuff D _ _
    have hl' : Outside.distance (m x) w.val = cuff D (I j) (m x) := congrFun hl x
    have hlw : Outside.distance (m x) w.val ≤ 1 / 8 := by
      have hh := hb j
      rw [he.self_of_nhds,(active_read h hs B (hI j).1 _ (hI j).2).1] at hh
      rw [hl']
      nlinarith
    have heq := ((A i).forms_near hs (hp i) hm (ha' i) he).self_of_nhds
    rw [heq]
    apply hA i m x hm (ha' i) Ω hn hr w hlw (τ j)
    rw [hl',hl]
    exact hw j
  refine ⟨τ,fun i => (hself i).1,fun i j hij => (ha₀ i j hij).1,?_,?_,?_⟩
  · intro i j
    rw [moment_lift h hs B (hI i).1 (hI i).2 hc he,hz,mul_zero]
  · intro i v
    rw [moment_lift h hs B (hI i).1 (hI i).2 hc he]
    exact hw i v
  intro i j
  by_cases hij : i = j
  · exact hij ▸ (hself i).2
  exact (ha₀ i j hij).2

end Torus

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
