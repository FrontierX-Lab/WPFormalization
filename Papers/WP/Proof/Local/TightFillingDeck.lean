import Papers.WP.Proof.Local.TightFillingPlane
import Papers.WP.Proof.Local.TightFillingLift

/-! A closed uniformizing surface and the kernel of the equivariant developing map. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.GenuineChildCut.TightFill
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BasedCarrier WP.V5.Local.CoreEndsDictionary
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Holonomy.Goldman.Periods
open Filling Filling.Developing

variable {R S : CofiniteSurfaceGroup} {g n : ℕ}
  (P : PeripheralSystem R.val (0 + n)) (Q : PeripheralSystem S.val 0)
  (D : ReferencePants R P g) (D' : ReferencePants S Q g)

local notation "L₀" => classicalLift (Deck R.val) (And.right (Subtype.property R.val))
local notation "L₁" => classicalLift (Deck S.val) (And.right (Subtype.property S.val))
local notation "G₀" => linearGroup R.val
local notation "G₁" => linearGroup S.val

include Q in
theorem closed : Function.Surjective (oldPoint (G₁)) := by
  let _ : DiscreteTopology (L₁).group := discreteLinear S.val
  let _ : IsCancelSMul (L₁).group ℍ := freeLinear S.val
  rintro (y | c)
  · exact ⟨y, rfl⟩
  exact Fin.elim0 ((peripheralCuspClassEquiv S.val L₁ Q).symm c)

theorem annihilate {Z : Type*} [Group Z] (φ : Deck R.val →* Z)
    (hφ : ∀ i, φ (P.generator i) = 1) (b : primitiveParabolics (L₀).group) :
    φ ((L₀).equivalence b.val) = 1 := by
  have hh := (lift_parabolic_iff R.val (L₀) b.val b.property.1).mpr b.property.2.1
  obtain ⟨i,d,k,_,hk⟩ := (P.complete _).mp hh
  rw [hk, map_mul, map_mul, map_inv, map_zpow, hφ, one_zpow, mul_one, mul_inv_cancel]

set_option maxHeartbeats 1500000 in
-- Reconcile the SL and PSL actions with the model homeomorphism on the filled surface.
include D D' in
theorem exists_plane :
    ∃ M : Plane R.val S.val, (∀ i, M.deck (P.generator i) = 1) ∧
      ∀ (Z : Type) [Group Z] (φ : Deck R.val →* Z), (∀ i, φ (P.generator i) = 1) →
        ∀ d, M.deck d = 1 → φ d = 1 := by
  let _ : DiscreteTopology (L₀).group := discreteLinear R.val
  let _ : IsCancelSMul (L₀).group ℍ := freeLinear R.val
  let _ : DiscreteTopology (L₁).group := discreteLinear S.val
  let _ : IsCancelSMul (L₁).group ℍ := freeLinear S.val
  let _ : Finite (ParabolicCuspClass G₀) := Finite.of_equiv _ (peripheralCuspClassEquiv R.val L₀ P)
  obtain ⟨J,_,_,_⟩ := Protected.partial_filling_homeomorph P Q D D'
  let U := (oldPoint_isOpenEmbedding G₁).isEmbedding.toHomeomorphOfSurjective (closed Q)
  let H := J.trans U.symm
  obtain ⟨F,e,hf,he⟩ := Protected.lift_equivariant G₀ G₁ (embedOld G₀ G₁ H)
  have hJ (z) : oldPoint G₁ (OrbitSurface.projection G₁ (F z)) =
      J (oldPoint G₀ (OrbitSurface.projection G₀ z)) := by
    rw [hf]
    exact U.apply_symm_apply _
  let E := (L₁).equivalence.toMonoidHom.comp (e.comp (L₀).equivalence.symm.toMonoidHom)
  have hs : Function.Surjective E := (L₁).equivalence.surjective.comp
    ((onto G₀ G₁ H F e hf he).comp (L₀).equivalence.symm.surjective)
  have ha (d : Deck R.val) (z : ℍ) : F ((d : PSL2) • z) = (E d : PSL2) • F z := by
    have h : ((L₀).equivalence.symm d) • z = (d : PSL2) • z := by
      exact (lift_action _ L₀ ((L₀).equivalence.symm d) z).symm.trans
        (congrArg (fun a : Deck R.val => (a : PSL2) • z) ((L₀).equivalence.apply_symm_apply d))
    rw [← h, he]
    exact (lift_action _ L₁ _ _).symm
  have ht (z w : ℍ) (h : F z = F w) : ∃ d, E d = 1 ∧ (d : PSL2) • z = w := by
    obtain ⟨a, h₁, h₂⟩ := fibre G₀ G₁ H F e hf he z w h
    refine ⟨(L₀).equivalence a, ?_, (lift_action _ L₀ a z).trans h₂⟩
    change (L₁).equivalence (e ((L₀).equivalence.symm _)) = 1
    rw [MulEquiv.symm_apply_apply, h₁, map_one]
  refine ⟨⟨E,F,hs,ha,ht,closed_positive Q⟩, ?_, ?_⟩
  · intro i
    have hk := Protected.meridian_deleted G₀ G₁ J F e hJ he
      (CoreEndsDictionary.peripheralPrimitive R.val L₀ P i) (closed Q _)
    exact (congrArg (L₁).equivalence hk).trans (L₁).equivalence.map_one
  intro Z hZ φ hφ d hd
  have h₀ : e ((L₀).equivalence.symm d) = 1 := (L₁).equivalence.injective
    (hd.trans (L₁).equivalence.map_one.symm)
  have h := quotient G₀ G₁ H F e hf he (φ.comp (L₀).equivalence.toMonoidHom)
    (annihilate P φ hφ) _ h₀
  exact (congrArg φ ((L₀).equivalence.apply_symm_apply d)).symm.trans h

end WP.V5.GenuineChildCut.TightFill
