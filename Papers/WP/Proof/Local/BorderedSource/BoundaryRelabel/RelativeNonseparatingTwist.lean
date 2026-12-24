import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.RelativeSeparatingTwist
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.BorderedRelabelCoordinateFibre
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.PhysicalTwistWordVariation
import Papers.WP.Proof.Geometry.FrameOrientation
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.FourHoledAbsoluteReciprocity

/-! The primitive direction and the choice of the actual adjacent
component give the signed twist in the nonseparating HNN presentation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.Statements
open WP.V5.Local.CoreMarking (physicalLength_inv)
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicCollar (quarterTurn_frameTranslation)
open WP.V5.RootedHolonomy.PositiveFrame (project)

/-- The original HNN presentation determines the holonomy from the
actual component subgroup and its connecting stable letter. -/
theorem nonseparating_hom_eq_of_same_component_values
    {R : CofiniteSurfaceGroup} {a : PSLAxis R.val} {U : CutSides a}
    (A : NonseparatingSides U) (hA : NonseparatingPresentation.{0} A)
    (f g : Deck R.val →* PSL2)
    (hLetter : f A.stableLetter = g A.stableLetter)
    (hLeft : ∀ v : componentStabilizer a U.left, f v.val = g v.val) : f = g := by
  let f₀ := f.comp (componentStabilizer a U.left).subtype
  obtain ⟨q,_,hOnly⟩ := hA PSL2 f₀ (f A.stableLetter) (fun e => by
    change (f A.stableLetter)⁻¹ * f e.val * f A.stableLetter =
      f (A.stableLetter⁻¹ * e.val * A.stableLetter)
    simp only [map_mul,map_inv])
  exact (hOnly f ⟨rfl,fun _ => rfl⟩).trans
    (hOnly g ⟨hLetter.symm,fun v => (hLeft v).symm⟩).symm

/-- The same physical nonseparating twist can be read with any actual
stable letter joining the two named components. -/
theorem nonseparating_twist_change_stable_letter
    {R : CofiniteSurfaceGroup} {a : PSLAxis R.val} {U : CutSides a}
    (A B : NonseparatingSides U)
    (hWord : A.stableLetter⁻¹ * B.stableLetter ∈ componentStabilizer a U.left)
    (rho tau : Representation R) (P : SL(2,ℝ)) (t : ℝ)
    (h : NonseparatingTwistRelation A rho tau P t) :
    NonseparatingTwistRelation B rho tau P t := by
  refine ⟨h.1,h.2.1,?_⟩
  let k := A.stableLetter⁻¹ * B.stableLetter
  have hK : tau.hom k = rho.hom k := h.2.1 ⟨k,hWord⟩
  change tau.hom B.stableLetter = physicalAxisTranslation P t * rho.hom B.stableLetter
  have hk : A.stableLetter*k = B.stableLetter := by dsimp only [k]; group
  calc
    _ = tau.hom A.stableLetter * tau.hom k := by rw [←map_mul,hk]
    _ = _ := by rw [h.2.2,hK,mul_assoc,←map_mul,hk]

/-- A relative marking transports the nonseparating twist when the
actual target stable letter joins the corresponding source components.
The exchanged-side case includes the same global conjugation as the
two-sided separating relation. -/
theorem relative_nonseparating_physical_twist_transport
    {R S : CofiniteSurfaceGroup} {a : PSLAxis R.val} {b : PSLAxis S.val}
    {U : CutSides a} {V : CutSides b}
    (A : NonseparatingSides U) (B : NonseparatingSides V)
    (e : Deck S.val →* Deck R.val) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (he : e b.deck = a.deck^s) (flip : Bool)
    (hLeft : ∀ v ∈ componentStabilizer b V.left,
      e v ∈ componentStabilizer a (if flip then U.right else U.left))
    (hWord : (if flip then A.stableLetter else A.stableLetter⁻¹) * e B.stableLetter ∈
      componentStabilizer a (if flip then U.right else U.left))
    (rho tau : Representation R) (P : SL(2,ℝ)) (t : ℝ)
    (h : NonseparatingTwistRelation A rho tau P t) :
    let rho' : Representation S := ⟨rho.hom.comp e⟩
    let tau' : Representation S := ⟨tau.hom.comp e⟩
    ∃ (Q : SL(2,ℝ)) (d : PSL2),
      NonseparatingTwistRelation B rho'
        ⟨(MulAut.conj d).toMonoidHom.comp tau'.hom⟩ Q
        (if flip then -((s : ℝ)*t) else (s : ℝ)*t) := by
  obtain ⟨Q,hQ,hTime⟩ := transported_axis_signed_normalization e rho P h.1 s hs he
  let T := physicalAxisTranslation P t
  have hSides := cut_side_readout_of_nonseparatingTwistRelation A rho tau P t h
  cases flip
  · refine ⟨Q,1,hQ,?_,?_⟩
    · intro v
      change 1*tau.hom (e v.val)*1⁻¹ = rho.hom (e v.val)
      simp only [one_mul,inv_one,mul_one]
      exact h.2.1 ⟨e v.val,hLeft v.val v.property⟩
    · let k := A.stableLetter⁻¹ * e B.stableLetter
      have hK : tau.hom k = rho.hom k := h.2.1 ⟨k,hWord⟩
      change 1*tau.hom (e B.stableLetter)*1⁻¹ =
        physicalAxisTranslation Q ((s : ℝ)*t) * rho.hom (e B.stableLetter)
      simp only [one_mul,inv_one,mul_one,hTime]
      have hk : A.stableLetter*k = e B.stableLetter := by dsimp only [k]; group
      calc
        _ = tau.hom A.stableLetter * tau.hom k := by rw [←map_mul,hk]
        _ = _ := by rw [h.2.2,hK,mul_assoc,←map_mul,hk]
  · refine ⟨Q,T⁻¹,hQ,?_,?_⟩
    · intro v
      change T⁻¹*tau.hom (e v.val)*(T⁻¹)⁻¹ = rho.hom (e v.val)
      rw [show tau.hom (e v.val) = T * rho.hom (e v.val) * T⁻¹ from
        hSides.2.2 ⟨e v.val,hLeft v.val v.property⟩]
      group
    · let k := A.stableLetter * e B.stableLetter
      have hK : tau.hom k = T*rho.hom k*T⁻¹ := hSides.2.2 ⟨k,hWord⟩
      change T⁻¹*tau.hom (e B.stableLetter)*(T⁻¹)⁻¹ =
        physicalAxisTranslation Q (-((s : ℝ)*t)) * rho.hom (e B.stableLetter)
      have hk : A.stableLetter⁻¹*k = e B.stableLetter := by dsimp only [k]; group
      rw [twist_negative_parameter,hTime]
      change _ = T⁻¹ * rho.hom (e B.stableLetter)
      calc
        _ = T⁻¹*((tau.hom A.stableLetter)⁻¹*tau.hom k)*(T⁻¹)⁻¹ := by
          rw [←map_inv,←map_mul,hk]
        _ = T⁻¹*((rho.hom A.stableLetter)⁻¹*rho.hom k) := by
          rw [h.2.2,hK]
          change T⁻¹*((T*rho.hom A.stableLetter)⁻¹*(T*rho.hom k*T⁻¹))*(T⁻¹)⁻¹ = _
          group
        _ = _ := by rw [←map_inv,←map_mul,hk]

#print axioms nonseparating_hom_eq_of_same_component_values
#print axioms nonseparating_twist_change_stable_letter
#print axioms relative_nonseparating_physical_twist_transport

end WP.V5.BoundaryRelabelProposal
