import Papers.WP.Proof.Local.TightPartialDiscs
import Papers.WP.Proof.Local.TightFillingCover

/-! The kernel of partial filling is generated normally by the forgotten labels. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.GenuineChildCut.TightFill
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BasedCarrier
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex WP.V5.Local.BorderedSource
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Holonomy.Goldman.Periods
open Filling Filling.Developing

variable {R S : CofiniteSurfaceGroup} {g p n : ℕ}
  (P : PeripheralSystem R.val (p + n)) (Q : PeripheralSystem S.val p)
  (D : ReferencePants R P g) (D' : ReferencePants S Q g)

local notation "L₀" => classicalLift (Deck R.val) (And.right (Subtype.property R.val))
local notation "L₁" => classicalLift (Deck S.val) (And.right (Subtype.property S.val))
local notation "G₀" => linearGroup R.val
local notation "G₁" => linearGroup S.val

local notation "U₀" => WP.Geometry.HyperbolicModel.OrbitSurface (G₀)
local notation "U₁" => WP.Geometry.HyperbolicModel.OrbitSurface (G₁)

variable (J : CompleteSurface R.val ≃ₜ CompleteSurface S.val)

abbrev back : C(U₁, CompleteSurface R.val) :=
  ⟨fun x => J.symm (oldPoint G₁ x), J.symm.continuous.comp (continuous_oldPoint G₁)⟩

theorem back_open : _root_.Topology.IsOpenEmbedding (back J) :=
  J.symm.isOpenEmbedding.comp (oldPoint_isOpenEmbedding G₁)

theorem meridian_free {Z : Type} [Group Z] (φ : Deck R.val →* Z)
    (hφ : ∀ i : Fin n, φ (P.generator (Fin.natAdd p i)) = 1)
    (hJ : ∀ i : Fin p, J (referenceCentre P (Fin.castAdd n i)) = referenceCentre Q i)
    (b : primitiveParabolics (G₀))
    (hb : newPoint G₀ (Quotient.mk (parabolicCuspSetoid G₀) b) ∈ range (back J)) :
    φ ((L₀).equivalence b.val) = 1 := by
  let _ : DiscreteTopology (L₀).group := discreteLinear R.val
  let _ : IsCancelSMul (L₀).group ℍ := freeLinear R.val
  obtain ⟨j,hj⟩ := (peripheralCuspClassEquiv R.val L₀ P).surjective
    (Quotient.mk (parabolicCuspSetoid G₀) b)
  have hn : p ≤ j.val := by
    by_contra! h
    let i : Fin p := ⟨j.val,h⟩
    have he : Fin.castAdd n i = j := Fin.ext rfl
    have ht := hJ i
    rw [he] at ht
    have hz : referenceCentre P j ∈ range (back J) := by
      change newPoint G₀ (peripheralCuspClassEquiv R.val L₀ P j) ∈ _
      rw [hj]
      exact hb
    obtain ⟨x,hx⟩ := hz
    have hw : oldPoint G₁ x = referenceCentre Q i := (J.symm_apply_eq.mp hx).trans ht
    exact Sum.inl_ne_inr hw
  let v : Fin n := ⟨j.val-p, by omega⟩
  have hv : Fin.natAdd p v = j := Fin.ext (by simp [v, Nat.add_sub_of_le hn])
  have hz : φ ((L₀).equivalence (peripheralPrimitive R.val L₀ P j).val) = 1 := by
    change φ ((L₀).equivalence ((L₀).equivalence.symm (P.generator j))) = 1
    exact (congrArg φ ((L₀).equivalence.apply_symm_apply _)).trans (hv ▸ hφ v)
  obtain ⟨a,h|h⟩ := (parabolicCuspClass_eq_iff G₀ (peripheralPrimitive R.val L₀ P j) b).mp hj
  · rw [h, map_mul, map_mul, map_inv, map_mul, map_mul, map_inv, hz,
      mul_one, mul_inv_cancel]
  rw [h, map_mul, map_mul, map_inv, map_inv, map_mul, map_mul, map_inv, map_inv, hz,
    inv_one, mul_one, mul_inv_cancel]

set_option maxHeartbeats 1800000 in
-- The cusp chart and both equivalent deck representations occur in all four output fields.
include D D' in
theorem exists_partial :
    ∃ M : Cover R.val S.val, IsLocalHomeomorph M.develop ∧
      (∀ i : Fin p, referenceUnorientedWord (M.deck (P.generator (Fin.castAdd n i))) =
        referenceUnorientedWord (Q.generator i)) ∧
      (∀ j : Fin n, M.deck (P.generator (Fin.natAdd p j)) = 1) ∧
      ∀ (Z : Type) [Group Z] (φ : Deck R.val →* Z),
        (∀ j : Fin n, φ (P.generator (Fin.natAdd p j)) = 1) →
        ∀ d, M.deck d = 1 → φ d = 1 := by
  let _ : DiscreteTopology (L₀).group := discreteLinear R.val
  let _ : IsCancelSMul (L₀).group ℍ := freeLinear R.val
  let _ : DiscreteTopology (L₁).group := discreteLinear S.val
  let _ : IsCancelSMul (L₁).group ℍ := freeLinear S.val
  let _ : Finite (ParabolicCuspClass G₀) := Finite.of_equiv _ (peripheralCuspClassEquiv R.val L₀ P)
  obtain ⟨J,hkeep,hdel,hOld⟩ := Protected.partial_filling_homeomorph P Q D D'
  let U := oldInclusionPartial G₁
  have hu (x : U₀) : J (oldPoint G₀ x) ∈ U.target := by
    rw [show U.target = _ from oldInclusionPartial_target G₁]
    exact hOld x
  let i : C(U₀,U₁) := ⟨fun x => U.symm (J (oldPoint G₀ x)),
    U.continuousOn_symm.comp_continuous (J.continuous.comp (continuous_oldPoint G₀)) hu⟩
  have hi (x) : back J (i x) = oldPoint G₀ x := J.symm_apply_eq.mpr (U.right_inv (hu x))
  have hio := open_source G₀ G₁ i (back J) (back_open J) hi
  have hs₀ := charts G₀ i (back J) (back_open J) hi
  obtain ⟨F,e,hf,he⟩ := Protected.lift_equivariant G₀ G₁ i
  have hJ (z) : oldPoint G₁ (OrbitSurface.projection G₁ (F z)) =
      J (oldPoint G₀ (OrbitSurface.projection G₀ z)) := by
    rw [hf]
    exact U.right_inv (hu _)
  let E := (L₁).equivalence.toMonoidHom.comp (e.comp (L₀).equivalence.symm.toMonoidHom)
  have hs : Function.Surjective E := (L₁).equivalence.surjective.comp
    ((onto_of_countable G₀ G₁ i hio F e hf he hs₀).comp (L₀).equivalence.symm.surjective)
  have ha (d : Deck R.val) (z : ℍ) : F ((d : PSL2) • z) = (E d : PSL2) • F z := by
    have h : ((L₀).equivalence.symm d) • z = (d : PSL2) • z := by
      exact (lift_action _ L₀ ((L₀).equivalence.symm d) z).symm.trans
        (congrArg (fun a : Deck R.val => (a : PSL2) • z) ((L₀).equivalence.apply_symm_apply d))
    rw [← h, he]
    exact (lift_action _ L₁ _ _).symm
  have ht (z w : ℍ) (h : F z = F w) : ∃ d, E d = 1 ∧ (d : PSL2) • z = w := by
    obtain ⟨a, h₁, h₂⟩ := partial_fibre G₀ G₁ i (back J) hi F e hf he z w h
    refine ⟨(L₀).equivalence a, ?_, (lift_action _ L₀ a z).trans h₂⟩
    change (L₁).equivalence (e ((L₀).equivalence.symm _)) = 1
    rw [MulEquiv.symm_apply_apply, h₁, map_one]
  refine ⟨⟨E,F,hs,ha,ht⟩, develop_local G₀ G₁ i hio F hf, ?_, ?_, ?_⟩
  · intro j
    obtain ⟨b,h|h⟩ := Protected.meridian_survives G₀ G₁ J F e hJ he
      (peripheralPrimitive R.val L₀ P (Fin.castAdd n j))
      (peripheralPrimitive S.val L₁ Q j) (hkeep j)
    · symm
      apply Quot.sound
      refine ⟨(L₁).equivalence b, Or.inl ?_⟩
      have h' := congrArg (L₁).equivalence h
      simp only [map_mul, map_inv, peripheralPrimitive, peripheralLift_project] at h'
      exact h'
    · symm
      apply Quot.sound
      refine ⟨(L₁).equivalence b, Or.inr ?_⟩
      have h' := congrArg (L₁).equivalence h
      simp only [map_mul, map_inv, peripheralPrimitive, peripheralLift_project] at h'
      exact h'
  · intro j
    have hk := Protected.meridian_deleted G₀ G₁ J F e hJ he
      (peripheralPrimitive R.val L₀ P (Fin.natAdd p j)) (hdel j)
    exact (congrArg (L₁).equivalence hk).trans (L₁).equivalence.map_one
  intro Z hZ φ hφ d hd
  have h₀ : e ((L₀).equivalence.symm d) = 1 := (L₁).equivalence.injective
    (hd.trans (L₁).equivalence.map_one.symm)
  have h := partial_quotient G₀ G₁ i (back J) (back_open J) hi F e hf he
    (φ.comp (L₀).equivalence.toMonoidHom) (meridian_free P Q J φ hφ hkeep) _ h₀
  exact (congrArg φ ((L₀).equivalence.apply_symm_apply d)).symm.trans h

end WP.V5.GenuineChildCut.TightFill
