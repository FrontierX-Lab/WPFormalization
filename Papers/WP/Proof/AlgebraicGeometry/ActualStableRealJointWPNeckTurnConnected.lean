import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckActiveOpen

/-! A connected family stays in a single labelled frame, including its meridian endpoints. -/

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


namespace Physical.Surgery
open WP.V5.Local.BorderedWP
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Holonomy.Goldman.Periods Origin Origin.Observation
open scoped UpperHalfPlane MatrixGroups
open ComplexEtale.Forget
open Collision
open Surface.Realizable Physical.Surgery ShortExit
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
variable {p q : Fin n}

open Holonomy

theorem active_across (hs : 2 < 2 * g + (n - 2)) {S : Set X₀}
    (hS : IsPreconnected S) (ha : ∀ y ∈ S, Active h p q y)
    {D : ReferencePants (R₀) (P₀) g} (F : ClassicalFNCoordinates D 0)
    {i : I₀} (hi : BasedWaist D i p q) {x : X₀} (hx : x ∈ S)
    (hl : cuff D i x < turnRadius) (y : X₀) (hy : y ∈ S) :
    cuff D i y < turnRadius := by
  by_contra! hh
  have hc : Continuous (cuff (L := 0) D i) := by
    rw [show cuff (L := 0) D i = fun z => (F.chart z).val.1 i from
      funext fun z => (chart_length F z i).symm]
    fun_prop
  obtain ⟨z,hz,he⟩ := hS.intermediate_value hx hy hc.continuousOn ⟨hl.le,hh⟩
  have hm := ha z hz
  cases n with
  | zero => exact Fin.elim0 p
  | succ n =>
    have hh' : 2 < 2 * g + n := by omega
    have hv := based_read hh' F hi z (he.le.trans (min_le_left _ _))
      (he.le.trans (min_le_right _ _))
    rw [he] at hv
    exact (ne_of_lt hm) hv.symm

theorem active_connected {T : Type} [TopologicalSpace T] {U : Set T}
    (hs : 2 < 2 * g + (n - 2)) (hp : p ≠ q) (m : T → X₀)
    (hc : ContinuousOn m U) (hu : IsPreconnected U) (ha : ∀ z ∈ U, Active h p q (m z))
    {a : T} (ha' : a ∈ U) :
    ∃ A : Phase h p q, ∀ z ∈ U, cuff A.D A.j (m z) < turnRadius ∧
      ∀ t, phase h A (pairTurn h p q t (m z)) = phase h A (m z) + t := by
  obtain ⟨D,i,⟨F⟩,hi,hl⟩ := active_frame h hs hp _ (ha a ha')
  let A : Phase h p q := ⟨D,F,i,hi,0⟩
  refine ⟨A,fun z hz => ?_⟩
  have hh : ∀ y ∈ m '' U, Active h p q y := by
    rintro _ ⟨z',hz',rfl⟩
    exact ha z' hz'
  have ht := active_across h hs (hu.image m hc) hh F hi (mem_image_of_mem m ha')
    hl _ (mem_image_of_mem m hz)
  exact ⟨ht,phase_turn h A hs _ ht⟩

theorem active_meridian {T : Type} [TopologicalSpace T] {U : Set T}
    (hs : 2 < 2 * g + (n - 2)) (hp : p ≠ q) (m : T → X₀)
    (hc : ContinuousOn m U) (hu : IsPreconnected U) (ha : ∀ z ∈ U, Active h p q (m z))
    {a b : T} (ha' : a ∈ U) (hb : m b = pairTurn h p q 1 (m a)) :
    ∃ A : Phase h p q, ContinuousOn (phase h A ∘ m) U ∧
      (∀ z ∈ U, cuff A.D A.j (m z) < turnRadius) ∧ phase h A (m b) = phase h A (m a) + 1 := by
  obtain ⟨A,hA⟩ := active_connected h hs hp m hc hu ha ha'
  exact ⟨A,(phase_continuous h A).comp_continuousOn hc,fun z hz => (hA z hz).1,
    by rw [hb]; exact (hA a ha').2 1⟩

end Physical.Surgery
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
