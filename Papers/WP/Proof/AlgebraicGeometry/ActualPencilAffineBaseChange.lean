import Papers.WP.Proof.AlgebraicGeometry.ActualPencilSocleFrame

/-! Pullback of an actual framed pencil to every affine base, using the
canonical affine-section tensor comparison on each chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.MarkedCurves.SocleCover
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.PencilLift

variable {X Y : Scheme.{0}} {A D ι : Type} [CommRing A] [CommRing D]
    {q : X ⟶ Spec (CommRingCat.of A)} {p : Y ⟶ Spec (CommRingCat.of D)}
    {f : Y ⟶ X} {a : Spec (CommRingCat.of D) ⟶ Spec (CommRingCat.of A)}

def Coordinates.restrict (C : Coordinates X) (f : Y ⟶ X) [IsAffineHom f] :
    Coordinates Y where
  U := f ⁻¹ᵁ C.U
  V := f ⁻¹ᵁ C.V
  g := f.app C.U C.g
  f := f.app C.V C.f
  affineU := C.affineU.preimage f
  affineV := C.affineV.preimage f
  cover := by rw [← f.preimage_sup, C.cover, f.preimage_top]
  basicU := by rw [← Scheme.preimage_basicOpen, C.basicU, f.preimage_inf]
  basicV := by rw [← Scheme.preimage_basicOpen, C.basicV, f.preimage_inf]
  reciprocal := by
    have h := congrArg (f.app (C.U ⊓ C.V)) C.reciprocal
    rw [map_mul, left, right, app_res, app_res, map_one] at h
    exact h

theorem ChartBasis.baseChange {U : X.Opens} {g : Γ(X, U)} {x : ι → Γ(X, U)}
    (B : ChartBasis q g x) (h : IsPullback f p q a) (hU : IsAffineOpen U) :
    ChartBasis p (f.app U g) (fun j => f.app U (x j)) := by
  let _ := (Spec.preimage a).hom.toAlgebra
  let _ : Algebra A Γ(X, U) := (affineGroundConstants q U).hom.toAlgebra
  let _ : Algebra D Γ(Y, f ⁻¹ᵁ U) := (affineGroundConstants p (f ⁻¹ᵁ U)).hom.toAlgebra
  have H : IsPullback f p q (Spec.map (CommRingCat.ofHom (algebraMap A D))) := by
    change IsPullback f p q (Spec.map (Spec.preimage a))
    rw [Spec.map_preimage]
    exact h
  obtain ⟨b, hb⟩ := B
  let E := affineSectionTensorEquiv H U hU
  refine ⟨(b.baseChange D).map E.toLinearEquiv, fun j n => ?_⟩
  rw [Basis.map_apply, Basis.baseChange_apply, hb]
  change affineSectionTensorEquiv H U hU (1 ⊗ₜ[A] (x j * g ^ n)) = _
  rw [affineSectionTensorEquiv_tmul, map_one, one_mul, map_mul, map_pow]

theorem affine_pullback (h : IsPullback f p q a) : IsAffineHom f :=
  MorphismProperty.of_isPullback h.flip (inferInstance : IsAffineHom a)

/-- Both input lists of generators pull back entry by entry. -/
def AffineFrame.baseChange {C : Coordinates X} {d : ι → ℕ} {o : ι}
    (B : AffineFrame q C d o) (h : IsPullback f p q a) :
    letI := affine_pullback h
    AffineFrame p (C.restrict f) d o := by
  let _ := affine_pullback h
  refine ⟨fun j => f.app C.U (B.x j), fun j => f.app C.V (B.y j),
    ?_, ?_, ?_, B.basisU.baseChange h C.affineU, B.basisV.baseChange h C.affineV⟩
  · rw [B.unitU, map_one]
  · rw [B.unitV, map_one]
  · intro j
    have he := congrArg (f.app (C.U ⊓ C.V)) (B.match_on j)
    rw [map_mul, map_pow, left, right, app_res, app_res, app_res] at he
    exact he

end WP.AlgebraicGeometry.MarkedCurves.PencilLift
