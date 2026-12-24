import Papers.WP.Proof.Local.GenuineCutModuli.OriginalOrientedCutTransportGroup
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalCutRelativeMarkedChildAction

/-! Actual oriented transport data on the original cut tree compose prior
to quotienting by changes of basepoint. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.CutTree

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.WPSource WP.V5.GenuineChildCut

variable (R : CofiniteSurfaceGroup) {n r : ℕ} (P : PeripheralSystem R.val n)
  (a : Fin r → PSLAxis R.val)

local notation "Γ" => R.val
local notation "V" => Vertex Γ a

/-- The actual oriented cut transport retains primitive conjugators and
their exact effect on every original incident lifted edge. -/
structure OriginalOrientedBasedCutTransport (f : MulAut (Deck Γ)) where
  conjugator : Fin r → Deck Γ
  word : ∀ i, f (a i).deck = conjugator i * (a i).deck * (conjugator i)⁻¹
  chambers : V ≃ V
  equivariant : ∀ (g : Deck Γ) (v : V), chambers (g • v) = f g • chambers v
  incidence : ∀ (i : Fin r) (d : Deck Γ) (v : V),
    (orderedLiftedWall Γ a i d).val ⊆ frontier (componentRegion Γ a v) →
    chambers v = (f d * conjugator i * d⁻¹) • v

namespace OriginalOrientedBasedCutTransport

variable {R a}

set_option maxHeartbeats 1000000 in
-- The original deck action must provide the complete based transport.
/-- Ambient inner transport is the original deck action on every chamber. -/
def inner (d : Deck Γ) : OriginalOrientedBasedCutTransport R a (MulAut.conj d) :=
  ⟨fun _ => d,(original_oriented_cut_transport_inner Γ a d).1,MulAction.toPerm d,
    fun g v => by
      change d • (g • v) = (d * g * d⁻¹) • (d • v); simp only [mul_smul,inv_smul_smul],
    (original_oriented_cut_transport_inner Γ a d).2⟩

set_option maxHeartbeats 1000000 in
-- The original composition supplies all dependent transport fields.
/-- Transport of the product is the original based composition. -/
def mul {f g : MulAut (Deck Γ)} (T : OriginalOrientedBasedCutTransport R a f)
    (U : OriginalOrientedBasedCutTransport R a g) :
    OriginalOrientedBasedCutTransport R a (f * g) :=
  let h := original_oriented_cut_transport_compose Γ a f g T.conjugator U.conjugator
    T.word U.word T.chambers U.chambers T.incidence U.incidence
  ⟨fun i => f (U.conjugator i) * T.conjugator i,h.1,U.chambers.trans T.chambers,
    fun d v => (congrArg T.chambers (U.equivariant d v)).trans (T.equivariant (g d) (U.chambers v)),
    h.2⟩

variable (hS : IsSimpleCut R.val a) (i₀ : Fin r)

set_option maxHeartbeats 1000000 in
-- The original uniqueness compares two complete transport records.
include hS i₀ in
/-- The exact original chamber transport is independent of the
primitive conjugators used to construct it. -/
theorem chambers_eq {f : MulAut (Deck Γ)} (T U : OriginalOrientedBasedCutTransport R a f) :
    T.chambers = U.chambers :=
  original_oriented_cut_transport_unique Γ a hS i₀ f T.conjugator U.conjugator
    T.word U.word T.chambers U.chambers T.incidence U.incidence

set_option maxHeartbeats 1000000 in
-- The original chamber return uses the full exact incidence record.
include hS i₀ in
/-- Every oriented based marking maps an actual chamber into its own
original deck orbit. -/
theorem exists_return_deck {f : MulAut (Deck Γ)}
    (T : OriginalOrientedBasedCutTransport R a f) (v : V) :
    ∃ d : Deck Γ, T.chambers v = d • v :=
  original_oriented_cut_transport_preserves_vertex_orbits Γ a hS i₀ f
    T.conjugator T.chambers T.incidence v


set_option maxHeartbeats 1000000 in
-- The original geometric representative provides all required transport fields.
include hS i₀ in
/-- Geometric positive primitive stabilizers admit original based
oriented cut transport on all actual incident chambers. -/
theorem exists_of_geometric
    (hArea : area Γ univ ≠ ⊤) (f : MulAut (Deck Γ)) (hf : GeometricMarkingChange P f)
    (hWord : ∀ i, ∃ d : Deck Γ, f (a i).deck = d * (a i).deck * d⁻¹) :
    Nonempty (OriginalOrientedBasedCutTransport R a f) := by
  classical
  choose d hd using hWord
  obtain ⟨_,F,hF,hAct⟩ := hf
  obtain ⟨E,hE,_,hSide⟩ :=
    exists_original_oriented_cut_halfSide_transport Γ a hS hArea i₀ f d hd F hF hAct
  exact ⟨⟨d,hd,E,hE,hSide⟩⟩

end OriginalOrientedBasedCutTransport

end WP.V5.Local.CutTree
