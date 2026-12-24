import Papers.WP.Proof.AlgebraicGeometry.ActualUniversalNodeCotangentComplex

/-! Determinant of the actual nodal cotangent presentation and its
normalization against the original adjunction class. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open Algebra
open WP.Geometry.ConicNativeExt WP.Geometry.HypersurfaceExt

namespace WP.AlgebraicGeometry.UniversalSmoothing

variable (R : Type) [CommRing R] (a : R)

private abbrev A := NodeTensor.CoordinateRing R a
private abbrev P := actualUniversalNodeCotangentExtension R a

private theorem principalConormal_bijective {C S : Type*} [CommRing C] [CommRing S] [Algebra C S]
    (Q : Algebra.Extension C S) (v : Q.ker) (hf : Q.ker = Ideal.span {v.val})
    (hReg : IsRegular v.val) :
    Function.Bijective (LinearMap.toSpanSingleton S Q.Cotangent (Algebra.Extension.Cotangent.mk v)) := by
  let f := v.val
  constructor
  · apply LinearMap.ker_eq_bot.mp
    refine (Submodule.eq_bot_iff _).mpr fun z hz => ?_
    let q := Q.σ z
    have hq : algebraMap Q.Ring S q = z := Q.algebraMap_σ z
    have hzero : z • Algebra.Extension.Cotangent.mk v = 0 := hz
    have h : Algebra.Extension.Cotangent.mk (q • v) = 0 := by
      rw [map_smul]
      change (algebraMap Q.Ring S q) • Algebra.Extension.Cotangent.mk v = 0
      rwa [hq]
    have hp := (Algebra.Extension.Cotangent.mk_eq_zero_iff (q • v)).mp h
    change q * f ∈ Q.ker ^ 2 at hp
    rw [hf, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hp
    obtain ⟨r, hr⟩ := hp
    have hqf : q = f * r := by
      apply hReg.right
      change q * f = f * r * f
      rw [hr, pow_two]
      dsimp only [f]
      ac_rfl
    have hk : q ∈ Q.ker := by
      rw [hf, Ideal.mem_span_singleton, hqf]
      exact dvd_mul_right f r
    exact hq.symm.trans (RingHom.mem_ker.mp hk)
  · intro z
    obtain ⟨y, rfl⟩ := Algebra.Extension.Cotangent.mk_surjective z
    have h : y.val ∈ Ideal.span {f} :=
      (congrArg (fun I : Ideal Q.Ring => y.val ∈ I) hf).mp y.property
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp h
    refine ⟨algebraMap Q.Ring S q, ?_⟩
    change q • Algebra.Extension.Cotangent.mk v = Algebra.Extension.Cotangent.mk y
    rw [← map_smul]
    exact congrArg (fun x : Q.ker => Algebra.Extension.Cotangent.mk x)
      (Subtype.ext (by change q * f = y.val; rw [hq, mul_comm]))

/-- The original nodal relation freely generates the actual conormal
module of the native two-term cotangent complex. -/
def actualUniversalNodeCotangentRelationFrame :
    A R a ≃ₗ[A R a] (P R a).Cotangent :=
  LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton (A R a) (P R a).Cotangent (actualUniversalNodeRelationCotangent R a))
    (principalConormal_bijective (P R a) (actualUniversalNodeRelation R a)
      (actualUniversalNodeCotangentExtension_ker R a) (zEquation_regular R a))

@[simp]
theorem actualUniversalNodeCotangentRelationFrame_one :
    actualUniversalNodeCotangentRelationFrame R a 1 =
      actualUniversalNodeRelationCotangent R a := by
  change LinearMap.toSpanSingleton (A R a) (P R a).Cotangent
    (actualUniversalNodeRelationCotangent R a) 1 = _
  exact LinearMap.toSpanSingleton_apply_one _ _ _

/-- The top exterior line of the actual ambient cotangent space. -/
abbrev actualUniversalNodeCotangentTop :=
  ⋀[A R a]^2 (P R a).CotangentSpace

private def topFrame {C M : Type*} [CommRing C] [AddCommGroup M] [Module C M]
    (B : Module.Basis (Fin 2) C M) : C ≃ₗ[C] (⋀[C]^2 M) :=
  ((B.exteriorPower 2).repr.trans (Finsupp.uniqueLinearEquiv C C fullPair)).symm

private def actualUniversalNodeCotangentTopFrame :
    A R a ≃ₗ[A R a] actualUniversalNodeCotangentTop R a :=
  topFrame (C := A R a) (M := (P R a).CotangentSpace) (actualUniversalNodeCotangentBasis R a)

/-- The determinant line of the actual two-term presentation, obtained
by taking the dual of the conormal line against the top ambient forms. -/
abbrev actualUniversalNodeCotangentDeterminant :=
  (P R a).Cotangent →ₗ[A R a] actualUniversalNodeCotangentTop R a

private def frameOfHom {C U V : Type*} [CommRing C] [AddCommGroup U] [Module C U]
    [AddCommGroup V] [Module C V] (e : C ≃ₗ[C] U) (f : C ≃ₗ[C] V) :
    C ≃ₗ[C] (U →ₗ[C] V) :=
  (LinearMap.ringLmapEquivSelf C C C).symm.trans (LinearEquiv.arrowCongr e f)

/-- The normalized determinant frame evaluates the original relation
against the ordered ambient top differential. -/
def actualUniversalNodeCotangentDeterminantFrame :
    A R a ≃ₗ[A R a] actualUniversalNodeCotangentDeterminant R a :=
  frameOfHom (C := A R a) (U := (P R a).Cotangent) (V := actualUniversalNodeCotangentTop R a)
    (actualUniversalNodeCotangentRelationFrame R a) (actualUniversalNodeCotangentTopFrame R a)

/-- The determinant of the native nodal cotangent presentation identifies
with the original principal adjunction Ext line. -/
def actualUniversalNodeCotangentDeterminant_adjunctionIso :
    letI := actualUniversalNodeNativeAdjunctionModule R a
    actualUniversalNodeCotangentDeterminant R a ≃ₗ[A R a] actualUniversalNodeNativeAdjunction R a :=
  (actualUniversalNodeCotangentDeterminantFrame R a).symm.trans
    (actualUniversalNodeNativeAdjunctionFrame R a)

/-- The original determinant generator maps to the original connecting
class of the ordered ambient differential. -/
theorem actualUniversalNodeCotangentDeterminant_adjunctionIso_frame :
    letI := actualUniversalNodeNativeAdjunctionModule R a
    actualUniversalNodeCotangentDeterminant_adjunctionIso R a
      (actualUniversalNodeCotangentDeterminantFrame R a 1) =
      connecting (ambientRing R) (zEquation R a) (topDifferentials R) (zEquation_regular R a) (volume R) := by
  change actualUniversalNodeNativeAdjunctionFrame R a
    ((actualUniversalNodeCotangentDeterminantFrame R a).symm
      (actualUniversalNodeCotangentDeterminantFrame R a 1)) = _
  rw [LinearEquiv.symm_apply_apply, actualUniversalNodeNativeAdjunctionFrame_one]

end WP.AlgebraicGeometry.UniversalSmoothing
