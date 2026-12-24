import Papers.WP.Proof.Geometry.CarrierPrimitiveAxes.Transport
import Papers.WP.Proof.Geometry.CoherentSL.Primitive
import Papers.WP.Proof.Geometry.HyperbolicCoincidentPrimitiveClasses

noncomputable section
universe u v
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.CarrierAxes
open Set WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel PrimitiveAxisBridge

variable (S : QuotientSurface.{u}) (C : PrimitiveGeometry.{u,v} S)
  (l : SL2Lift (sourceDeck S))
local instance : DiscreteTopology l.group := CoherentLift.source_lift_discrete S l
local instance : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free S l

/-- The actual ambient deck element of the ORIGINAL positive-period axis. -/
def axisElement (γ : C.Primitive) : l.group :=
  (deckEquiv l.group).symm (CoherentLift.axisToSL S l (C.representative γ)).deck

theorem axisElement_deck (γ : C.Primitive) :
    deckEquiv l.group (axisElement S C l γ) =
      (CoherentLift.axisToSL S l (C.representative γ)).deck :=
  (deckEquiv l.group).apply_symm_apply _

theorem axisElement_translates (γ : C.Primitive) (t : ℝ) :
    axisElement S C l γ • (C.representative γ).axis t =
      (C.representative γ).axis (t + C.length γ) := by
  have h := (CoherentLift.axisToSL S l (C.representative γ)).translates t
  rw [← axisElement_deck, deckEquiv_apply] at h
  exact h

theorem axisElement_primitive (γ : C.Primitive) :
    ∀ b : l.group, ∀ m : ℕ, 2 ≤ m → b ^ m ≠ axisElement S C l γ := by
  intro b m hm he
  apply (CoherentLift.axisToSL S l (C.representative γ)).primitive (deckEquiv l.group b) m hm
  simpa only [map_pow, axisElement_deck] using congrArg (deckEquiv l.group) he

theorem axisElement_hyperbolic (γ : C.Primitive) :
    2 < |Matrix.trace (axisElement S C l γ : SL(2, ℝ)).val| :=
  Axial.AxisClassification.hyperbolic_of_positive_axis _ _ (C.representative γ).isometry
    (C.length γ) (C.representative γ).period_pos (axisElement_translates S C l γ)

/-- Ordinary ambient primitivity is preserved under genuine conjugation. -/
theorem conjugate_primitive {G : Type*} [Group G] (a d : G)
    (hp : ∀ b : G, ∀ m : ℕ, 2 ≤ m → b ^ m ≠ a) :
    ∀ b : G, ∀ m : ℕ, 2 ≤ m → b ^ m ≠ d * a * d⁻¹ := by
  intro b m hm he
  apply hp (d⁻¹ * b * d) m hm
  calc
    _ = d⁻¹ * b ^ m * d := by simpa only [inv_inv] using (conj_pow (i := m) (a := d⁻¹) (b := b))
    _ = a := by rw [he]; group

/-- Distinct ORIGINAL primitive classes cannot have commuting actual based
conjugates. The proof uses the already proved actual hyperbolic centralizer,
not a new normalizer/centralizer premise. -/
theorem eq_of_conjugates_commute (hc : S.domain = univ) (γ δ : C.Primitive)
    (d e : l.group)
    (h : Commute (d * axisElement S C l γ * d⁻¹) (e * axisElement S C l δ * e⁻¹)) : γ = δ := by
  let a := axisElement S C l γ
  let b := axisElement S C l δ
  let A := d * a * d⁻¹
  let B := e * b * e⁻¹
  have hA : 2 < |Matrix.trace (A : SL(2, ℝ)).val| := by
    change 2 < |Matrix.trace ((d : SL(2, ℝ)) * (a : SL(2, ℝ)) * (d : SL(2, ℝ))⁻¹).val|
    rw [Axial.trace_conjugate]
    exact axisElement_hyperbolic S C l γ
  have hpA := conjugate_primitive a d (axisElement_primitive S C l γ)
  have hpB := conjugate_primitive b e (axisElement_primitive S C l δ)
  obtain ⟨n, hn⟩ := (Axial.PrimitiveRoots.commute_iff_zpow_of_primitive_root l.group A A hA hpA
    1 (by norm_num) (by simp) B).mp h.symm
  have heq := FreeLoops.eq_or_inv_of_primitive_zpow A B hpB n hn
  have hrel : ∃ c : l.group, b = c * a * c⁻¹ ∨ b = c * a⁻¹ * c⁻¹ := by
    refine ⟨e⁻¹ * d, ?_⟩
    rcases heq with heq | heq
    · left
      change e * b * e⁻¹ = d * a * d⁻¹ at heq
      calc
        b = e⁻¹ * (e * b * e⁻¹) * e := by group
        _ = _ := by rw [heq]; group
    · right
      change e * b * e⁻¹ = (d * a * d⁻¹)⁻¹ at heq
      calc
        b = e⁻¹ * (e * b * e⁻¹) * e := by group
        _ = _ := by rw [heq]; group
  apply (CoherentLift.primitiveEquiv S hc C l).injective
  apply (Classes.class_eq_iff l.group _ _).mpr
  obtain ⟨c, heq | heq⟩ := hrel
  · refine ⟨deckEquiv l.group c, Or.inl ?_⟩
    simpa only [a, b, map_mul, map_inv, axisElement_deck] using congrArg (deckEquiv l.group) heq
  · refine ⟨deckEquiv l.group c, Or.inr ?_⟩
    simpa only [a, b, map_mul, map_inv, axisElement_deck] using congrArg (deckEquiv l.group) heq

end WP.V5.Stage1.CarrierAxes
