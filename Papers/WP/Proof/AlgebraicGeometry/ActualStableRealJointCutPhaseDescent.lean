import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutPhaseUnique
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckActiveOpen

/-! The normalized one-form and curvature from the locally finite phase atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff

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


namespace TurnAtlas

variable {h} (T : TurnAtlas h p q)
local notation "d" => WP.dimension g n
local notation "I" => TurnAtlas.Index T
variable {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass (actualWPPeripheral g n h) 0}
    {x : RealModel (WP.dimension g n)}

variable {s : RealModel (WP.dimension g n) → BorderedWP.Moduli (actualWPPeripheral g n h) 0}

def LocalLift (s : V → U₀) (x : V) (m : V → X₀) : Prop :=
  Represented m x ∧ Active h p q (m x) ∧ ∀ᶠ y in 𝓝 x, s y = forgetMarking (P₀) 0 (m y)

open Classical in
def forms (s : V → U₀) (x : V) : Alt d 1 × Alt d 2 :=
  if e : ∃ m, LocalLift (p := p) (q := q) s x m then
    (T.angular e.choose x,T.horizontalForm e.choose x)
  else 0

theorem forms_eq (hm : LocalLift (p := p) (q := q) s x m) :
    T.forms s x = (T.angular m x,T.horizontalForm m x) := by
  have e : ∃ u, LocalLift (p := p) (q := q) s x u := ⟨m,hm⟩
  rw [forms,dite_eq_left e]
  obtain ⟨hu,ha,he⟩ := e.choose_spec
  obtain ⟨l,r⟩ := T.unique_fields hu hm.1 ha hm.2.1 (by
    filter_upwards [he,hm.2.2] with y hy hy' using hy.symm.trans hy')
  exact Prod.ext l r

theorem forms_near (hs : 2 < 2 * g + (n - 2)) (hp : p ≠ q) (hm : Represented m x)
    (ha : Active h p q (m x))
    (he : ∀ᶠ y in 𝓝 x, s y = forgetMarking (P₀) 0 (m y)) :
    ∀ᶠ y in 𝓝 x, T.forms s y = (T.angular m y,T.horizontalForm m y) := by
  filter_upwards [same_lift hm,hm.continuous.eventually
    ((active_open h hs hp).eventually_mem ha),eventually_eventually_nhds.mpr he]
    with y hy h' h'' using T.forms_eq (m := m) ⟨hy,h',h''⟩

end TurnAtlas
end Physical.Surgery
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
