import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPSourceCuffTransport
import Papers.WP.Proof.Geometry.HyperbolicAxis

/-! Transfer the fixed marked source's exact twist curve to the actual
finite physical axis, including the possible exchange of its two shores. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.RootedHolonomy.PositiveFrame (project)
open WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicCollar (diagonal_inv)

namespace WP.V5.Brownian.BC.FiniteForestGeometry

/-- The physical twist has the opposite source parameter if its two sides
are exchanged by the fixed marking. -/
def actualFiniteWPTransportTwistParameter (swap : Bool) (t : ℝ) : ℝ :=
  if swap then -t else t

/-- The re-centered transporter for the source twist when the two
physical sides have been exchanged. -/
def actualFiniteWPTransportTwistFrame (A : SL(2, ℝ)) (swap : Bool) (t : ℝ) : SL(2, ℝ) :=
  if swap then A * diagonal t * A⁻¹ else 1

/-- The literal source twist representation in the actual finite deck basis. -/
def actualFiniteWPTransportTwistRepresentation {A B : CofiniteSurfaceGroup}
    (E : Deck A.val ≃* Deck B.val) (σ : ℝ → Representation A)
    (Q : SL(2, ℝ)) (swap : Bool) (t : ℝ) : Representation B :=
  let L := project (actualFiniteWPTransportTwistFrame Q swap t)
  ⟨(MulAut.conj L).toMonoidHom.comp
    ((σ (actualFiniteWPTransportTwistParameter swap t)).hom.comp E.symm.toMonoidHom)⟩

/-- Reversing the physical unit translation uses its inverse. -/
private theorem transported_twist_neg (Q : SL(2, ℝ)) (t : ℝ) :
    physicalAxisTranslation Q (-t) = (physicalAxisTranslation Q t)⁻¹ := by
  change project (Q * diagonal (-t) * Q⁻¹) = (project (Q * diagonal t * Q⁻¹))⁻¹
  rw [←map_inv,←diagonal_inv]
  congr 1
  group

/-- The precise marking on both original chamber subgroups transports
the source twist to a unit physical twist of the literal target cuff. -/
theorem actual_finite_wp_transported_separating_twist {A B : CofiniteSurfaceGroup}
    {a : PSLAxis A.val} (U : CutSides a) {b : PSLAxis B.val} (V : CutSides b)
    (E : Deck A.val ≃* Deck B.val) (hWord : b.deck = E a.deck)
    (ρ : Representation A) (hE : ∀ d, ρ.hom d = (E d : PSL2))
    (σ : ℝ → Representation A) (Q : SL(2, ℝ)) (swap : Bool)
    (hL : ∀ d : Deck A.val, d ∈ FN.componentStabilizer a U.left ↔
      E d ∈ FN.componentStabilizer b (if swap then V.right else V.left))
    (hR : ∀ d : Deck A.val, d ∈ FN.componentStabilizer a U.right ↔
      E d ∈ FN.componentStabilizer b (if swap then V.left else V.right))
    (hTw : ∀ t, SeparatingTwistRelation U ρ (σ t) Q t) :
    ∀ t, SeparatingTwistRelation V ⟨(Deck B.val).subtype⟩
      (actualFiniteWPTransportTwistRepresentation E σ Q swap t) Q t := by
  intro t
  have hNormal : NormalizesImageAxis (R := B) ⟨(Deck B.val).subtype⟩ b.deck Q := by
    have hNorm := (hTw t).1
    unfold NormalizesImageAxis at hNorm ⊢
    change 0 < physicalLength (b.deck : PSL2) ∧
      (b.deck : PSL2) = physicalAxisTranslation Q (physicalLength (b.deck : PSL2))
    rwa [hE,←hWord] at hNorm
  have hEval (d : Deck B.val) : ρ.hom (E.symm d) = (d : PSL2) := by
    rw [hE,E.apply_symm_apply]
  cases swap
  · refine ⟨hNormal,fun d => ?_,fun d => ?_⟩
    · have hd : E.symm d.val ∈ FN.componentStabilizer a U.left := by
        apply (hL _).mpr
        simpa only [E.apply_symm_apply,Bool.false_eq_true,ite_false] using d.property
      have he := (hTw t).2.1 ⟨E.symm d.val,hd⟩
      change (σ t).hom (E.symm d.val) = ρ.hom (E.symm d.val) at he
      simpa [actualFiniteWPTransportTwistRepresentation,actualFiniteWPTransportTwistParameter,
        actualFiniteWPTransportTwistFrame,hEval] using he
    · have hd : E.symm d.val ∈ FN.componentStabilizer a U.right := by
        apply (hR _).mpr
        simpa only [E.apply_symm_apply,Bool.false_eq_true,ite_false] using d.property
      have he := (hTw t).2.2 ⟨E.symm d.val,hd⟩
      change (σ t).hom (E.symm d.val) =
        physicalAxisTranslation Q t * ρ.hom (E.symm d.val) * (physicalAxisTranslation Q t)⁻¹ at he
      simpa [actualFiniteWPTransportTwistRepresentation,actualFiniteWPTransportTwistParameter,
        actualFiniteWPTransportTwistFrame,hEval] using he
  · refine ⟨hNormal,fun d => ?_,fun d => ?_⟩
    · have hd : E.symm d.val ∈ FN.componentStabilizer a U.right := by
        apply (hR _).mpr
        simpa only [E.apply_symm_apply,ite_true] using d.property
      have he := (hTw (-t)).2.2 ⟨E.symm d.val,hd⟩
      let P := physicalAxisTranslation Q t
      change (σ (-t)).hom (E.symm d.val) =
        physicalAxisTranslation Q (-t) * ρ.hom (E.symm d.val) *
          (physicalAxisTranslation Q (-t))⁻¹ at he
      rw [transported_twist_neg,hEval] at he
      change (σ (-t)).hom (E.symm d.val) = P⁻¹ * (d.val : PSL2) * (P⁻¹)⁻¹ at he
      change P * (σ (-t)).hom (E.symm d.val) * P⁻¹ = (d.val : PSL2)
      rw [he]
      group
    · have hd : E.symm d.val ∈ FN.componentStabilizer a U.left := by
        apply (hL _).mpr
        simpa only [E.apply_symm_apply,ite_true] using d.property
      have he := (hTw (-t)).2.1 ⟨E.symm d.val,hd⟩
      change (σ (-t)).hom (E.symm d.val) = ρ.hom (E.symm d.val) at he
      change physicalAxisTranslation Q t * (σ (-t)).hom (E.symm d.val) *
        (physicalAxisTranslation Q t)⁻¹ = _
      rw [he,hEval]
      rfl

end WP.V5.Brownian.BC.FiniteForestGeometry
