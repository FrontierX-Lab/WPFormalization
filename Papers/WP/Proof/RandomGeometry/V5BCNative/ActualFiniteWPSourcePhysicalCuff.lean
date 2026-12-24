import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPSourceTwistPath
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPTransportTwistPath
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPPhysicalCuffPairing
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPSourceFamily
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPOriginalLiftArea

/-! The source marked FN twist and the actual finite fan variation are
the same geometric path, with the two possible physical coorientations. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Filter
open scoped UpperHalfPlane MatrixGroups Topology ContDiff BigOperators
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.Statements WP.V5.Local.CutTree WP.V5.Stage1.CuspFourier
open WP.V5.RootedHolonomy.PositiveFrame (project)
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Brownian.BC.Geometry

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common VertexRoot FiniteForestCoding OpeningHead

variable {s : Shape} {x : Coordinates s} (hx : StrictAdmissible 0 s x)
  [inst : ∀ y : Coordinates s, Fintype (Vertex (.inl ⟨s, y⟩))]
  (R : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩)
  {A : CofiniteSurfaceGroup} {P : PeripheralSystem A.val (s.numLeaves + 2)}
  (E : Deck A.val ≃* Deck (openingOldReference R.val).val)
  (ρ : MarkedRepresentation P)

local notation "S" => R.val.cusps
local notation "Γ" => (openingOldReference R.val).val
local notation "o" => Fin.last (s.numLeaves + 1)
local notation "Cell" => ActualOriginQuotientFanCell S o
local notation "I" => Fin (pantsDimension 0 (s.numLeaves + 2))

set_option maxHeartbeats 1900000 in
-- The same genuine true cuff derivative is read in the fixed marked source and native fan.
/-- Each fixed source cuff gives the exact transported strict path and
physical contraction in the original finite intrinsic variables. -/
theorem actual_finite_wp_source_physical_cuff_pairing
    (hE : ∀ d, ρ.val.hom d = (E d : PSL2))
    {D : ReferencePants A P 0} (F : ClassicalFNCoordinates D) (i : I) [Fintype Cell] :
    let c := (actualFiniteShapeWordEquiv x R.val).symm (E (D.axis i).deck)
    ∃ (u : ℝ → Coordinates s) (a : Cell → Fin 3 → Fin (s.numLeaves + 2))
      (b : Cell → Fin 3 → FreeGroup (LeafIndex s)) (ε η : ℝ),
      (ε = 1 ∨ ε = -1) ∧ (η = 1 ∨ η = -1) ∧
      u 0 = bcFiniteForestLogLambdaRatios s x ∧ ContDiffAt ℝ 1 u 0 ∧
      (∀ t k, originKleinPole (actualFiniteShapeUnitCuspAxialRow R.val (a t k) (b t k) 1) =
        actualOriginQuotientFanVertex S o t k) ∧
      let w (t : Cell) (k : Fin 3) :=
        b t k * actualFiniteShapePeripheralWord R.val (a t k) * (b t k)⁻¹
      let variation (f : ℝ → Coordinates s) (t : Cell) (k : Fin 3) :=
        deriv (fun r => actualFiniteShapeUnitLogLambda s (f r) (w t k) (w t (k + 1))) 0
      (∀ᶠ r in 𝓝 0, ∃ (y : Coordinates s) (hy : StrictAdmissible 0 s y)
        (T : ActualFiniteNormalizedRealization ⟨⟨s, y⟩, hy⟩),
        u r = bcFiniteForestLogLambdaRatios s y ∧
        (F.chart (toMarkedClass (actualFiniteWPSourceFixedMarkedShape hx hy R T E ρ hE))).val =
          ((F.chart (toMarkedClass ρ)).val.1,
            fun j => (F.chart (toMarkedClass ρ)).val.2 j + if j = i then η * r else 0)) ∧
      ∀ (Y : ℝ → {y : Coordinates s // StrictAdmissible 0 s y})
        (_T : ∀ t, ActualFiniteNormalizedRealization ⟨⟨s, (Y t).val⟩, (Y t).property⟩)
        (z : ℝ → Coordinates s), ContDiffAt ℝ 1 z 0 →
        z 0 = bcFiniteForestLogLambdaRatios s x →
        (∀ᶠ t in 𝓝 0, z t = bcFiniteForestLogLambdaRatios s (Y t).val) →
        ∃ dl : ℝ, HasDerivAt
          (fun t => physicalLength (project (actualFiniteShapeRelativeWordSL s (z t) c))) dl 0 ∧
          ∑ t, actualOriginCyclicLogLambdaPair (variation u t) (variation z t) = -ε * dl := by
  intro c
  classical
  let G := actualFiniteShapeWordEquiv x R.val
  let e := G.trans E.symm
  have hSourceSep : SeparatingPresentation.{0} (D.sides i) := by
    apply separating_presentation_of_marked_parabolic_basis (D.sides i)
      (D.simple i) (D.presentation i) e
    intro j
    apply (ρ.property.typePreserving (e (FreeGroup.of j))).mp
    rw [hE]
    change IsParabolicPSL ((E (E.symm (G (FreeGroup.of j))) : Deck Γ) : PSL2)
    rw [E.apply_symm_apply]
    obtain ⟨k,hk⟩ := actual_finite_terminal_word_is_peripheral x hx R j
    rw [show G (FreeGroup.of j) = _ from hk]
    exact R.val.cusps.peripheral.parabolic k
  obtain ⟨a₀,D₀,swap,hWord,hSimple,hL,hR,hSep⟩ :=
    exists_actual_finite_wp_marked_single_cuff_transport_with_presentation
      ρ E hE (D.axis i) (D.sides i) (D.simple i)
  obtain ⟨σ,B,Q,z,Y,T,hTw,hChart,hz,hDiff,_,_,hNear⟩ :=
    exists_actual_finite_wp_source_separating_twist_path hx R E ρ hE F i
  let η : ℝ := if swap then -1 else 1
  let k := actualFiniteWPTransportTwistParameter swap
  let L := actualFiniteWPTransportTwistFrame B swap
  let Q' t := L t * Q (k t)
  let σ' := actualFiniteWPTransportTwistRepresentation E (fun t => (σ t).val) B swap
  let u := z ∘ k
  have hη : η = 1 ∨ η = -1 := by cases swap <;> simp [η]
  have hK (t : ℝ) : k t = η * t := by
    cases swap <;> simp [k,η,actualFiniteWPTransportTwistParameter]
  have hk₀ : k 0 = 0 := by rw [hK,mul_zero]
  have hk : ContDiffAt ℝ 1 k 0 := by
    rw [show k = (fun t => η * t) from funext hK]
    exact contDiffAt_const.mul contDiffAt_id
  have hu : ContDiffAt ℝ 1 u 0 := ((by rwa [hk₀] : ContDiffAt ℝ 1 z (k 0))).comp 0 hk
  have hu₀ : u 0 = bcFiniteForestLogLambdaRatios s x := by
    change z (k 0) = _
    rwa [hk₀]
  have hC := hk.continuousAt
  have hNear' : ∀ᶠ t in 𝓝 0, z (k t) = bcFiniteForestLogLambdaRatios s (Y (k t)).val ∧
      ∀ d, (project (Q (k t)))⁻¹ * (σ (k t)).val.hom d * project (Q (k t)) =
        (actualFiniteCommonShapeRepresentation x (Y (k t)).val R.val (T (k t)).val).hom (E d) := by
    rw [ContinuousAt,hk₀] at hC
    exact hC.eventually hNear
  have hNearQ : ∀ᶠ t in 𝓝 0, ∀ w : FreeGroup (LeafIndex s),
      (project (Q' t))⁻¹ * (σ' t).hom (G w) * project (Q' t) =
        project (actualFiniteShapeRelativeWordSL s (u t) w) := by
    filter_upwards [hNear'] with t ht w
    let p := project (L t)
    let q := project (Q (k t))
    let d := E.symm (G w)
    change (project (L t * Q (k t)))⁻¹ *
      (p * (σ (k t)).val.hom d * p⁻¹) * project (L t * Q (k t)) = _
    rw [project.map_mul]
    change (p * q)⁻¹ * (p * (σ (k t)).val.hom d * p⁻¹) * (p * q) = _
    rw [show (p*q)⁻¹ * (p*(σ (k t)).val.hom d*p⁻¹) * (p*q) =
      q⁻¹ * (σ (k t)).val.hom d * q by group]
    rw [ht.2 d,show E d = G w from E.apply_symm_apply _]
    change (actualFiniteCommonShapeRepresentation x (Y (k t)).val R.val (T (k t)).val).hom
        (actualFiniteShapeWordEquiv x R.val w) =
      project (actualFiniteShapeRelativeWordSL s (z (k t)) w)
    rw [ht.1,actual_finite_shape_relative_word_projects s _ (Y (k t)).property (T (k t)).val]
    exact actual_finite_common_shape_representation_word x _ R.val (T (k t)).val w
  have hTw' := actual_finite_wp_transported_separating_twist (D.sides i) D₀ E hWord
    ρ.val hE (fun t => (σ t).val) B swap hL hR hTw
  have hId : (actualFiniteCommonShapeNativeMarkedRepresentation hx hx R R).val =
      (⟨(Deck Γ).subtype⟩ : Representation (openingOldReference R.val)) := by
    have hHom : (actualFiniteCommonShapeNativeMarkedRepresentation hx hx R R).val.hom =
        (Deck Γ).subtype := by
      ext d
      let w := G.symm d
      have he := actual_finite_common_shape_representation_word x x R.val R.val w
      rw [G.apply_symm_apply] at he
      exact he
    exact congrArg Representation.mk hHom
  rw [←hId] at hTw'
  obtain ⟨hf,_⟩ := actual_finite_wp_labelled_lift_cofinite ⟨s, x⟩ R.val
  let γ := (S).lift.equivalence.symm a₀.deck
  have hγWord : (S).lift.equivalence γ = a₀.deck := (S).lift.equivalence.apply_symm_apply _
  have hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val| := by
    apply hyperbolic_of_positive_axis _ a₀.axis a₀.isometry a₀.period a₀.period_pos
    intro t
    change (QuotientGroup.mk (γ : SL(2, ℝ)) : PSL2) • a₀.axis t = _
    rw [(S).lift.projects γ,hγWord]
    exact a₀.translates t
  obtain ⟨_,_,_,_,ι,_⟩ :=
    actual_origin_axial_base_wall_contacts_enumerated_by_period S o hf a₀ γ hγ hγWord
  let _ : Finite (ActualOriginAxialBaseWallContacts S o a₀) :=
    Finite.of_injective ι.symm ι.symm.injective
  obtain ⟨a,b,ε,hε,hPoles,hPair⟩ := actual_finite_wp_physical_cuff_pairing_of_twist_path hx R o
    hf a₀ D₀ hSimple (hSep hSourceSep) σ' B Q' u hTw' hNearQ γ hγ hγWord
  refine ⟨u,a,b,ε,η,hε,hη,hu₀,hu,hPoles,?_,?_⟩
  · filter_upwards [hNear'] with t ht
    refine ⟨(Y (k t)).val,(Y (k t)).property,T (k t),ht.1,?_⟩
    have hMarked : toMarkedClass (σ (k t)) =
        toMarkedClass (actualFiniteWPSourceFixedMarkedShape hx
          (Y (k t)).property R (T (k t)) E ρ hE) := by
      apply Quot.sound
      exact ⟨project (Q (k t)),fun d => (ht.2 d).symm⟩
    rw [←hMarked,hChart,hK]
  · simpa only [hWord] using hPair

end WP.V5.Brownian.BC.FiniteForestGeometry
