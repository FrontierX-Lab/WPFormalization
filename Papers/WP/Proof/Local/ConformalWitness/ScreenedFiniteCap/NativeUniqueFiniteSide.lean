import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.NativeWaistFiniteSide
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.FiniteSideUniqueness
import Papers.WP.Proof.Local.ConformalWitness.CuspDiskFamily.NativePointArea

/-! The unique finite side of a simple primitive waist in the original
infinite area quotient, using exactly the actual X.1 existence statement. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Local.WordGraphBorel WP.V5.Stage1 WP.V5.Stage1.CyclicMetric
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))

local instance uniqueSideDeckFree : IsCancelSMul (Deck Γ) ℍ :=
  CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
local instance uniqueSideLiftDiscrete : DiscreteTopology l.group :=
  CoherentLift.lift_discrete (Deck Γ) l
local instance uniqueSideLiftFree : IsCancelSMul l.group ℍ := CoherentLift.lift_free (Deck Γ) l

local notation "Q" => WP.Geometry.HyperbolicModel.OrbitSurface l.group
local notation "π" => WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group
local notation "A" => WP.Geometry.HyperbolicModel.OrbitSurface.area l.group

/-- A finite side of the actual rooted group is unique on the same original
infinite area surface, and the cap may use its original coherent lift. -/
theorem unique_finite_coherent_waist_side
    (hΓ : QuotientGeometrySpecification Γ) (hArea : area Γ univ = ⊤)
    (hSides : ∀ a : PSL2, IsPrimitiveIn Γ.val.group a → IsAxial a →
      hasSimpleWaistTrace Γ a → ∃ x : ℍ, x ∉ translatedAxis Γ a ∧ waistOpenSideArea Γ a x < ⊤)
    (c : Classes.Primitive l.group)
    (hSimple : InjOn (π ∘ (Classes.representative l.group c).axis) (Ico 0 (Classes.length l.group c))) :
    ∃! U : Set Q, A U ≠ ⊤ ∧
      ∃ x ∉ Classes.trace l.group c, U = connectedComponentIn (Classes.trace l.group c)ᶜ x := by
  have hSides' : ∀ a : PSL2, IsPrimitiveIn Γ.val.group a → IsAxial a →
      hasSimpleWaistTrace Γ a → ∃ p : WaistSideRoot, p.val.1 = (Γ,a) ∧
        waistOpenSideArea Γ a p.val.2 < ⊤ := by
    intro a hp ha hs
    obtain ⟨x,hx,hF⟩ := hSides a hp ha hs
    exact ⟨⟨((Γ,a),x),hp.1,ha,hx⟩,rfl,hF⟩
  obtain ⟨x,hx,hF⟩ := finite_sides_on_coherent_lift_of_native_waist_sides Γ l hΓ hSides' c hSimple
  refine ⟨_,⟨hF,x,hx,rfl⟩,?_⟩
  rintro U ⟨hU,y,hy,rfl⟩
  exact actual_simple_waist_finite_side_unique l.group c hSimple
    ((actual_lift_total_area Γ l).trans hArea) y x hy hx hU hF

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
