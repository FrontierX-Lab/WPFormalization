import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.WaistComponentArea
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.SimpleWaistBorel
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.WaistSideStabilizer
import Papers.WP.Proof.Geometry.CoherentSL.Restriction
import Papers.WP.Proof.Geometry.HyperbolicBoundedClassRepresentative

/-! The genuine finite side of X.1 on the original coherent covering model. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.Joint
open WP.V5.Stage1 WP.V5.Stage1.CyclicMetric WP.V5.Task2.CriticalMoving.Joint
open WP.V5.Local.WordGraphBorel WP.V5.Local.AxisIntersection
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))

local instance : IsCancelSMul (Deck Γ) ℍ :=
  CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
local instance : DiscreteTopology l.group := CoherentLift.lift_discrete (Deck Γ) l
local instance : IsCancelSMul l.group ℍ := CoherentLift.lift_free (Deck Γ) l

local notation "π" => WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group
local notation "A" => WP.Geometry.HyperbolicModel.OrbitSurface.area l.group

/-- The actual finite-side assertion for native PSL waists gives the same
finite sides for the original coherent quotient used in X.5 and X.6. -/
theorem finite_sides_on_coherent_lift_of_native_waist_sides
    (hΓ : QuotientGeometrySpecification Γ)
    (hSides : ∀ a : PSL2, IsPrimitiveIn Γ.val.group a → IsAxial a →
      hasSimpleWaistTrace Γ a → ∃ p : WaistSideRoot, p.val.1 = (Γ,a) ∧
        waistOpenSideArea Γ a p.val.2 < ⊤) :
    ∀ c : Classes.Primitive l.group,
      InjOn (π ∘ (Classes.representative l.group c).axis) (Ico 0 (Classes.length l.group c)) →
      ∃ z ∉ Classes.trace l.group c,
        A (connectedComponentIn (Classes.trace l.group c)ᶜ z) ≠ ⊤ := by
  intro c hSimple
  let u := Classes.representative l.group c
  let b := (deckEquiv l.group).symm u.deck
  let a : PSL2 := l.equivalence b
  let e := liftHomeomorph Γ l
  have he (z : ℍ) : e (π z) = projection Γ z := rfl
  have hDeck : u.deck = deckEquiv l.group b := ((deckEquiv l.group).apply_symm_apply u.deck).symm
  have hMove (t : ℝ) : (b : SL(2,ℝ)) • u.axis t = u.axis (t + u.period) := by
    have h := u.translates t
    rw [hDeck, deckEquiv_apply] at h
    exact h
  have hPrim : IsPrimitiveIn Γ.val.group a := (CoherentLift.primitiveIn_iff (Deck Γ) l b).mpr (by
    refine ⟨?_,?_⟩
    · intro hb
      have h := hMove 0
      rw [hb, Subgroup.coe_one, one_smul, zero_add] at h
      exact u.period_pos.ne (u.isometry.injective h)
    · intro d n hn hd
      apply u.primitive (deckEquiv l.group d) n hn
      rw [← map_pow, hd, ← hDeck])
  have hMovePSL (t : ℝ) : a • u.axis t = u.axis (t + u.period) := by
    change (l.equivalence b : PSL2) • u.axis t = _
    rw [CoherentLift.lift_action]
    exact hMove t
  have ha : IsAxial a := ⟨u.axis,u.isometry,u.period,u.period_pos,hMovePSL⟩
  have hS : hasSimpleWaistTrace Γ a :=
    (hasSimpleWaistTrace_iff_proj_injective Γ a hPrim.1 u.axis u.isometry
      u.period u.period_pos hMovePSL).mpr (by
        intro s hs t ht h
        exact hSimple hs ht (e.injective ((he _).trans (h.trans (he _).symm))))
  have hC : Classes.trace l.group c = π '' axisSet a := by
    rw [axisSet_eq_range a u.axis u.isometry u.period u.period_pos hMovePSL]
    simpa only [u, Classes.class_representative] using
      (Classes.trace_classOf l.group (Classes.representative l.group c))
  obtain ⟨p,hPair,hFin⟩ := hSides a hPrim ha hS
  have hAvoid : p.val.2 ∉ translatedAxis Γ a := by simpa only [hPair] using p.property.2.2
  have hz : π p.val.2 ∉ Classes.trace l.group c := by
    rw [hC]
    rintro ⟨w,hw,hwz⟩
    obtain ⟨d,hd⟩ := (WP.Geometry.HyperbolicModel.OrbitSurface.projection_eq_iff l.group _ _).mp hwz
    exact hAvoid (mem_iUnion.mpr ⟨l.equivalence d,w,hw,
      (CoherentLift.lift_action (Deck Γ) l d w).trans hd⟩)
  refine ⟨π p.val.2,hz,?_⟩
  let S := connectedComponentIn (Classes.trace l.group c)ᶜ (π p.val.2)
  have hTrace : e '' Classes.trace l.group c = projection Γ '' axisSet a := by
    rw [hC, image_image]
    rfl
  have hI : e '' S = waistOpenSide Γ a p.val.2 := by
    have h := e.image_connectedComponentIn (show π p.val.2 ∈ (Classes.trace l.group c)ᶜ from hz)
    rw [e.image_compl, hTrace, he] at h
    exact h
  have hMP := liftForward_measurePreserving Γ l hΓ
  have hEmb : MeasurableEmbedding (liftForward Γ l) := e.toMeasurableEquiv.measurableEmbedding
  have hArea : area Γ (e '' S) = A S := by
    change area Γ (liftForward Γ l '' S) = A S
    rw [← hMP.map_eq, hEmb.map_apply, (liftForward_bijective Γ l).injective.preimage_image]
  rw [hI, ← waistOpenSideArea_eq_area Γ l a hPrim.1 ha] at hArea
  exact hArea ▸ hFin.ne

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
