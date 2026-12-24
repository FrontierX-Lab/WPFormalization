import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeContractionCech
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-! Exactness of the real contraction complex after flat change of the original affine node. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

open scoped TensorProduct

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

variable {B : Type} [CommRing B] (u v : B)

private abbrev A := OriginalRing u v
private abbrev L := LeftChart v
private abbrev R := RightChart u
private abbrev O := LaurentPolynomial B

local instance contractionCechChartRing (a : B) : CommRing (NodeTensor.CoordinateRing B a) :=
  Ideal.Quotient.commRing (NodeTensor.equationIdeal B a)

local instance contractionCechLeftAlgebra : Algebra (A u v) (L v) where
  smul a x := contractLeft u v a * x
  algebraMap := (contractLeft u v).toRingHom
  commutes' a x := mul_comm (contractLeft u v a) x
  smul_def' _ _ := rfl
local instance contractionCechRightAlgebra : Algebra (A u v) (R u) where
  smul a x := contractRight u v a * x
  algebraMap := (contractRight u v).toRingHom
  commutes' a x := mul_comm (contractRight u v a) x
  smul_def' _ _ := rfl
local instance contractionCechOverlapAlgebra : Algebra (A u v) (O (B := B)) :=
  ((leftOverlap v).comp (contractLeft u v)).toRingHom.toAlgebra

local instance contractionCechLeftSMul : SMul (A u v) (L v) :=
  (contractionCechLeftAlgebra u v).toSMul
local instance contractionCechRightSMul : SMul (A u v) (R u) :=
  (contractionCechRightAlgebra u v).toSMul
local instance contractionCechOverlapSMul : SMul (A u v) (O (B := B)) :=
  (contractionCechOverlapAlgebra u v).toSMul
local instance contractionCechLeftModule : Module (A u v) (L v) :=
  (contractionCechLeftAlgebra u v).toModule
local instance contractionCechRightModule : Module (A u v) (R u) :=
  (contractionCechRightAlgebra u v).toModule
local instance contractionCechOverlapModule : Module (A u v) (O (B := B)) :=
  (contractionCechOverlapAlgebra u v).toModule

private def expandedLeftOverlap : L v →ₐ[A u v] O (B := B) where
  toRingHom := (leftOverlap v).toRingHom
  commutes' _ := rfl

private def expandedRightOverlap : R u →ₐ[A u v] O (B := B) where
  toRingHom := (rightOverlap u).toRingHom
  commutes' a := by
    change rightOverlap u (contractRight u v a) = leftOverlap v (contractLeft u v a)
    exact (AlgHom.congr_fun (contract_agrees_on_overlap u v) a).symm

/-- The actual restrictions are linear for the original nodal coordinate-ring action. -/
def contractionCechRestriction : A u v →ₗ[A u v] L v × R u :=
  (Algebra.linearMap (A u v) (L v)).prod (Algebra.linearMap (A u v) (R u))

/-- The original nodal ring acts on the actual Čech differential through the contraction. -/
def contractionCechOverOriginal : L v × R u →ₗ[A u v] O (B := B) :=
  (expandedLeftOverlap u v).toLinearMap.comp (LinearMap.fst (A u v) (L v) (R u)) -
    (expandedRightOverlap u v).toLinearMap.comp (LinearMap.snd (A u v) (L v) (R u))

/-- Restriction, gluing and the Laurent difference give the exact complex of
the actual affine charts as modules over the original node. -/
theorem contractionCechOverOriginal_exact :
    Function.Exact (contractionCechRestriction u v) (contractionCechOverOriginal u v) := by
  intro x
  change leftOverlap v x.1 - rightOverlap u x.2 = 0 ↔
    ∃ a : A u v, (contractLeft u v a, contractRight u v a) = x
  rw [sub_eq_zero]
  constructor
  · intro h
    obtain ⟨a, ⟨ha, hb⟩, _⟩ := contraction_glue_regularFunctions u v x.1 x.2 h
    exact ⟨a, Prod.ext ha hb⟩
  · rintro ⟨a, rfl⟩
    exact AlgHom.congr_fun (contract_agrees_on_overlap u v) a

/-- The exact two-chart contraction complex remains exact after any flat module change
over the original node, including every affine étale coefficient chart. -/
theorem contractionCechOverOriginal_flat_exact
    (S : Type) [AddCommGroup S] [Module (A u v) S] [Module.Flat (A u v) S] :
    Function.Exact ((contractionCechRestriction u v).lTensor S)
      ((contractionCechOverOriginal u v).lTensor S) :=
  Module.Flat.lTensor_exact S (contractionCechOverOriginal_exact u v)

/-- The actual affine contraction Čech complex is short exact over the
original affine nodal ring. -/
theorem contractionCechOverOriginal_shortExact :
    Function.Injective (contractionCechRestriction u v) ∧
      Function.Exact (contractionCechRestriction u v) (contractionCechOverOriginal u v) ∧
      Function.Surjective (contractionCechOverOriginal u v) := by
  refine ⟨?_, contractionCechOverOriginal_exact u v, ?_⟩
  · intro a b h
    change (contractLeft u v a, contractRight u v a) =
      (contractLeft u v b, contractRight u v b) at h
    obtain ⟨c, _, hc⟩ := contraction_glue_regularFunctions u v
      (contractLeft u v a) (contractRight u v a) (AlgHom.congr_fun (contract_agrees_on_overlap u v) a)
    exact (hc a ⟨rfl, rfl⟩).trans (hc b ⟨congrArg Prod.fst h.symm, congrArg Prod.snd h.symm⟩).symm
  · exact contractionCechDifferential_surjective u v

/-- Flat change of the original affine curve coefficients preserves all
three exactness statements of the genuine contraction Čech complex. -/
theorem contractionCechOverOriginal_flat_shortExact
    (S : Type) [AddCommGroup S] [Module (A u v) S] [Module.Flat (A u v) S] :
    Function.Injective ((contractionCechRestriction u v).lTensor S) ∧
      Function.Exact ((contractionCechRestriction u v).lTensor S)
        ((contractionCechOverOriginal u v).lTensor S) ∧
      Function.Surjective ((contractionCechOverOriginal u v).lTensor S) := by
  obtain ⟨hi, hEx, hs⟩ := contractionCechOverOriginal_shortExact u v
  exact ⟨Module.Flat.lTensor_preserves_injective_linearMap _ hi,
    Module.Flat.lTensor_exact S hEx, LinearMap.lTensor_surjective S hs⟩

section AffineChange

variable (T : Type) [CommRing T] [Algebra (A u v) T]

/-- Restriction from the actual scalar-extended left nodal chart to the
actual scalar-extended Laurent overlap. -/
def contractionCechLeftTensorRestriction :
    T ⊗[A u v] L v →ₐ[A u v] T ⊗[A u v] O (B := B) :=
  Algebra.TensorProduct.map (.id (A u v) T) (expandedLeftOverlap u v)

/-- Restriction from the actual scalar-extended right nodal chart to the
same actual scalar-extended Laurent overlap. -/
def contractionCechRightTensorRestriction :
    T ⊗[A u v] R u →ₐ[A u v] T ⊗[A u v] O (B := B) :=
  Algebra.TensorProduct.map (.id (A u v) T) (expandedRightOverlap u v)

/-- The first Čech differential of the literal affine tensor chart. -/
def contractionCechTensorDifference :
    (T ⊗[A u v] L v) × (T ⊗[A u v] R u) → T ⊗[A u v] O (B := B) :=
  fun z => contractionCechLeftTensorRestriction u v T z.1 -
    contractionCechRightTensorRestriction u v T z.2

private theorem contractionCechTensorDifference_prodRight (x : T ⊗[A u v] (L v × R u)) :
    contractionCechTensorDifference u v T (TensorProduct.prodRight (A u v) (A u v) T (L v) (R u) x) =
      (contractionCechOverOriginal u v).lTensor T x := by
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    rcases x with ⟨l, r⟩
    simp only [contractionCechTensorDifference, TensorProduct.prodRight_tmul, contractionCechLeftTensorRestriction,
      contractionCechRightTensorRestriction, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      LinearMap.lTensor_tmul, contractionCechOverOriginal, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.fst_apply, LinearMap.snd_apply, AlgHom.toLinearMap_apply, TensorProduct.tmul_sub]
  | add x y hx hy =>
    simp only [contractionCechTensorDifference, map_add, Prod.fst_add, Prod.snd_add] at hx hy ⊢
    rw [add_sub_add_comm, hx, hy]

/-- The actual Laurent Čech differential is surjective after flat affine
base change of the original node, on the literal affine coordinate rings. -/
theorem contractionCechTensorDifference_surjective [Module.Flat (A u v) T] :
    Function.Surjective (contractionCechTensorDifference u v T) := by
  intro a
  obtain ⟨z, hz⟩ := (contractionCechOverOriginal_flat_shortExact u v T).2.2 a
  exact ⟨TensorProduct.prodRight (A u v) (A u v) T (L v) (R u) z,
    (contractionCechTensorDifference_prodRight u v T z).trans hz⟩

/-- The actual coefficient map of the flat affine curve into its two
literal expanded tensor charts. -/
def contractionCechTensorUnit (z : T) : (T ⊗[A u v] L v) × (T ⊗[A u v] R u) :=
  (z ⊗ₜ[A u v] 1, z ⊗ₜ[A u v] 1)

private theorem contractionCechTensorUnit_rid (b : T ⊗[A u v] A u v) :
    contractionCechTensorUnit u v T (TensorProduct.rid (A u v) T b) =
      TensorProduct.prodRight (A u v) (A u v) T (L v) (R u) ((contractionCechRestriction u v).lTensor T b) := by
  induction b using TensorProduct.inductionOn with
  | tmul t a =>
    rw [TensorProduct.rid_tmul, LinearMap.lTensor_tmul, TensorProduct.prodRight_tmul]
    change ((a • t) ⊗ₜ[A u v] (1 : L v), (a • t) ⊗ₜ[A u v] (1 : R u)) =
      (t ⊗ₜ[A u v] algebraMap (A u v) (L v) a, t ⊗ₜ[A u v] algebraMap (A u v) (R u) a)
    rw [TensorProduct.smul_tmul, TensorProduct.smul_tmul]
    simp only [Algebra.smul_def, mul_one]
  | add x y hx hy =>
    simp only [map_add, contractionCechTensorUnit, TensorProduct.add_tmul] at hx hy ⊢
    rw [← hx, ← hy, Prod.mk_add_mk]

/-- Compatible sections on the actual flat affine contraction chart
ascend uniquely from their original coefficient ring. -/
theorem contractionCechTensorUnit_exact [Module.Flat (A u v) T] :
    Function.Injective (contractionCechTensorUnit u v T) ∧
      Function.Exact (contractionCechTensorUnit u v T) (contractionCechTensorDifference u v T) := by
  let e := TensorProduct.prodRight (A u v) (A u v) T (L v) (R u)
  let r := TensorProduct.rid (A u v) T
  obtain ⟨hi, h, _⟩ := contractionCechOverOriginal_flat_shortExact u v T
  constructor
  · intro a b hab
    have he : e ((contractionCechRestriction u v).lTensor T (r.symm a)) =
        e ((contractionCechRestriction u v).lTensor T (r.symm b)) := by
      rw [← contractionCechTensorUnit_rid, ← contractionCechTensorUnit_rid,
        r.apply_symm_apply, r.apply_symm_apply]
      exact hab
    exact r.symm.injective (hi (e.injective he))
  · intro z
    constructor
    · intro hz
      have he : (contractionCechOverOriginal u v).lTensor T (e.symm z) = 0 := by
        rw [← contractionCechTensorDifference_prodRight, e.apply_symm_apply]
        exact hz
      obtain ⟨a, ha⟩ := (h _).mp he
      refine ⟨r a, ?_⟩
      rw [contractionCechTensorUnit_rid, ha, e.apply_symm_apply]
    · rintro ⟨a, rfl⟩
      simp only [contractionCechTensorDifference, contractionCechTensorUnit,
        contractionCechLeftTensorRestriction, contractionCechRightTensorRestriction,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one, sub_self]

end AffineChange

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
