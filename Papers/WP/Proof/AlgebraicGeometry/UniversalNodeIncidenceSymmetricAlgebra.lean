import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeDualModule
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic

/-! The symmetric algebra of the actual marked ideal dual is the incidence algebra. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial WP.Geometry.NodeAlgebra
open scoped Polynomial.Bivariate

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

variable {B : Type*} [CommRing B] (u v : B)

local instance incidenceOriginalRingCommRing : CommRing (OriginalRing u v) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing B (u * v)))

private abbrev A := OriginalRing u v
private abbrev D := MarkedNodeIdeal u v →ₗ[A u v] A u v
private abbrev P := (A u v)[X][Y]

local instance incidenceOneVariableCommRing : CommRing (Polynomial (A u v)) := Polynomial.commRing
local instance incidenceBivariateCommRing : CommRing (P u v) := Polynomial.commRing

private def x : A u v := nodeQuotient u v (innerX B)
private def y : A u v := nodeQuotient u v (outerY B)
private def U : A u v := nodeQuotient u v (Polynomial.C (Polynomial.C u))
private def V : A u v := nodeQuotient u v (Polynomial.C (Polynomial.C v))

private def firstIncidencePolynomial : P u v :=
  innerX (A u v) * C (C (x u v)) - outerY (A u v) * C (C (U u v))

private def secondIncidencePolynomial : P u v :=
  innerX (A u v) * C (C (V u v)) - outerY (A u v) * C (C (y u v))

/-- The actual homogeneous linear incidence ideal of the node expansion. -/
def incidenceIdeal : Ideal (P u v) :=
  Ideal.span {firstIncidencePolynomial u v, secondIncidencePolynomial u v}

abbrev IncidenceAlgebra := P u v ⧸ incidenceIdeal u v

local instance incidenceAlgebraCommRing : CommRing (IncidenceAlgebra u v) :=
  Ideal.Quotient.commRing (incidenceIdeal u v)

private def S : IncidenceAlgebra u v := Ideal.Quotient.mk _ (innerX (A u v))

private def T : IncidenceAlgebra u v := Ideal.Quotient.mk _ (outerY (A u v))

private theorem incidence_first :
    x u v • S u v = U u v • T u v := by
  have h : Ideal.Quotient.mk (incidenceIdeal u v) (firstIncidencePolynomial u v) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  rw [firstIncidencePolynomial,map_sub,map_mul,map_mul,sub_eq_zero] at h
  rw [Algebra.smul_def,Algebra.smul_def,mul_comm _ (S u v),mul_comm _ (T u v)]
  exact h

private theorem incidence_second :
    V u v • S u v = y u v • T u v := by
  have h : Ideal.Quotient.mk (incidenceIdeal u v) (secondIncidencePolynomial u v) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  rw [secondIncidencePolynomial,map_sub,map_mul,map_mul,sub_eq_zero] at h
  rw [Algebra.smul_def,Algebra.smul_def,mul_comm _ (S u v),mul_comm _ (T u v)]
  exact h

private def dualPairMap : A u v × A u v →ₗ[A u v] D u v where
  toFun z := z.1 • markedNodeDualRight u v + z.2 • markedNodeDualLeft u v
  map_add' z w := by simp only [Prod.fst_add,Prod.snd_add,add_smul]; abel
  map_smul' r z := by simp [smul_add,smul_smul,smul_eq_mul]

private def incidencePairMap : A u v × A u v →ₗ[A u v] IncidenceAlgebra u v where
  toFun z := z.1 • T u v + z.2 • S u v
  map_add' z w := by simp only [Prod.fst_add,Prod.snd_add,add_smul]; abel
  map_smul' r z := by simp [smul_add,smul_smul,smul_eq_mul]

private theorem dualPairMap_surjective : Function.Surjective (dualPairMap u v) := by
  intro z
  obtain ⟨r,s,h⟩ := markedNodeDual_generatorsSpan u v z
  exact ⟨⟨r,s⟩,h.symm⟩

private theorem dualPairMap_ker_le :
    LinearMap.ker (dualPairMap u v) ≤ LinearMap.ker (incidencePairMap u v) := by
  rintro ⟨r,s⟩ h
  have h' : r • markedNodeDualRight u v + s • markedNodeDualLeft u v = 0 :=
    LinearMap.mem_ker.mp h
  obtain ⟨a,b,hr,hs⟩ := markedNodeDual_relations_generate u v r s h'
  change r = a*U u v+b*y u v at hr
  change s = -(a*x u v)-b*V u v at hs
  change r • T u v + s • S u v = 0
  rw [hr,hs]
  calc
    _ = a • (U u v • T u v - x u v • S u v) +
        b • (y u v • T u v - V u v • S u v) := by
      simp only [add_smul,sub_smul,neg_smul,mul_smul,smul_sub]
      abel
    _ = 0 := by rw [← incidence_first, ← incidence_second]; simp

private def dualToIncidence : D u v →ₗ[A u v] IncidenceAlgebra u v :=
  ((LinearMap.ker (dualPairMap u v)).liftQ (incidencePairMap u v) (dualPairMap_ker_le u v)).comp
    ((dualPairMap u v).quotKerEquivOfSurjective (dualPairMap_surjective u v)).symm.toLinearMap

private theorem dualToIncidence_apply_pair (p : A u v × A u v) :
    dualToIncidence u v (dualPairMap u v p) = incidencePairMap u v p := by
  unfold dualToIncidence
  rw [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearMap.quotKerEquivOfSurjective_symm_apply,
    Submodule.liftQ_apply]

private theorem dualToIncidence_left :
    dualToIncidence u v (markedNodeDualLeft u v) = S u v := by
  have h := dualToIncidence_apply_pair u v ((0,1) : A u v × A u v)
  simpa [dualPairMap,incidencePairMap] using h

private theorem dualToIncidence_right :
    dualToIncidence u v (markedNodeDualRight u v) = T u v := by
  have h := dualToIncidence_apply_pair u v ((1,0) : A u v × A u v)
  simpa [dualPairMap,incidencePairMap] using h

private abbrev Sym := SymmetricAlgebra (A u v) (D u v)

private def evalIncidence : P u v →ₐ[A u v] Sym u v :=
  Polynomial.aevalAeval
    (SymmetricAlgebra.ι (A u v) (D u v) (markedNodeDualLeft u v))
    (SymmetricAlgebra.ι (A u v) (D u v) (markedNodeDualRight u v))

private def incidenceToSymmetric : IncidenceAlgebra u v →ₐ[A u v] Sym u v :=
  Ideal.Quotient.liftₐ (incidenceIdeal u v) (evalIncidence u v) (by
    change incidenceIdeal u v ≤ RingHom.ker (evalIncidence u v).toRingHom
    rw [incidenceIdeal, Ideal.span_le]
    rintro p (hp | hp)
    · rw [hp]
      change evalIncidence u v (firstIncidencePolynomial u v) = 0
      have h := congrArg (SymmetricAlgebra.ι (A u v) (D u v))
        (markedNodeDual_x_left_eq_u_right u v)
      simp only [map_smul,Algebra.smul_def] at h
      simp only [firstIncidencePolynomial,evalIncidence,innerX,outerY,map_sub,map_mul,
        Polynomial.aeval_X,Polynomial.aevalAeval_Y,Polynomial.aevalAeval_C,Polynomial.aeval_C]
      change algebraMap (A u v) (Sym u v) (x u v) *
        SymmetricAlgebra.ι _ _ (markedNodeDualLeft u v) =
          algebraMap (A u v) (Sym u v) (U u v) *
            SymmetricAlgebra.ι _ _ (markedNodeDualRight u v) at h
      linear_combination h
    · rw [hp]
      change evalIncidence u v (secondIncidencePolynomial u v) = 0
      have h := congrArg (SymmetricAlgebra.ι (A u v) (D u v))
        (markedNodeDual_v_left_eq_y_right u v)
      simp only [map_smul,Algebra.smul_def] at h
      simp only [secondIncidencePolynomial,evalIncidence,innerX,outerY,map_sub,map_mul,
        Polynomial.aeval_X,Polynomial.aevalAeval_Y,Polynomial.aevalAeval_C,Polynomial.aeval_C]
      change algebraMap (A u v) (Sym u v) (V u v) *
        SymmetricAlgebra.ι _ _ (markedNodeDualLeft u v) =
          algebraMap (A u v) (Sym u v) (y u v) *
            SymmetricAlgebra.ι _ _ (markedNodeDualRight u v) at h
      linear_combination h)

private theorem incidenceToSymmetric_S :
    incidenceToSymmetric u v (S u v) =
      SymmetricAlgebra.ι (A u v) (D u v) (markedNodeDualLeft u v) :=
  Polynomial.aevalAeval_X (R := A u v) (A := Sym u v) _ _

private theorem incidenceToSymmetric_T :
    incidenceToSymmetric u v (T u v) =
      SymmetricAlgebra.ι (A u v) (D u v) (markedNodeDualRight u v) :=
  Polynomial.aevalAeval_Y (R := A u v) (A := Sym u v) _ _

/-- The projective incidence equations present the actual symmetric algebra of the dual
of the original nodal marking ideal. -/
def markedNodeDualSymmetricAlgebraIso : Sym u v ≃ₐ[A u v] IncidenceAlgebra u v := by
  let f := SymmetricAlgebra.lift (dualToIncidence u v)
  let g := incidenceToSymmetric u v
  refine AlgEquiv.ofAlgHom f g ?_ ?_
  · apply Ideal.Quotient.algHom_ext
    apply (Polynomial.aevalAevalEquiv (A u v) (IncidenceAlgebra u v)).symm.injective
    apply Prod.ext
    · change f (g (S u v)) = S u v
      rw [show g (S u v) = _ from incidenceToSymmetric_S u v]
      exact (SymmetricAlgebra.lift_ι_apply _ _).trans (dualToIncidence_left u v)
    · change f (g (T u v)) = T u v
      rw [show g (T u v) = _ from incidenceToSymmetric_T u v]
      exact (SymmetricAlgebra.lift_ι_apply _ _).trans (dualToIncidence_right u v)
  · apply SymmetricAlgebra.algHom_ext
    ext z
    obtain ⟨r,s,rfl⟩ := markedNodeDual_generatorsSpan u v z
    change g (f (SymmetricAlgebra.ι _ _ _)) = SymmetricAlgebra.ι _ _ _
    have hT : f (SymmetricAlgebra.ι _ _ (markedNodeDualRight u v)) = T u v :=
      (SymmetricAlgebra.lift_ι_apply _ _).trans (dualToIncidence_right u v)
    have hS : f (SymmetricAlgebra.ι _ _ (markedNodeDualLeft u v)) = S u v :=
      (SymmetricAlgebra.lift_ι_apply _ _).trans (dualToIncidence_left u v)
    simp only [map_add,map_smul,hT,hS,show g (T u v) = _ from incidenceToSymmetric_T u v,
      show g (S u v) = _ from incidenceToSymmetric_S u v]

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
