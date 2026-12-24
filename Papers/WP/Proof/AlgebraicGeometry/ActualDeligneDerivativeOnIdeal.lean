import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneSectionDifferential

/-! Differentiation along the section is linear on its actual ideal. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open WP.Geometry.SectionConormal
open WP.AlgebraicGeometry.ActualRelativeAffineCanonicalLine
open TensorProduct KaehlerDifferential Opposite
open scoped TensorProduct

namespace Adjunction

variable {R : Type} [CommRing R] {X Y : Scheme.{0}} [X.IsSeparated]
    {p : X ⟶ Spec (CommRingCat.of R)}
    (F : ∀ x : X, ActualRelativeCanonicalModuleFrame p x) (σ : Y ⟶ X)

local notation "M" => actualCanonicalModuleAtlasLine F
local notation "N" => Functor.obj (Scheme.Modules.pullback σ) (M)
local notation "P" => Functor.obj (Scheme.Modules.pushforward σ) (N)
local notation "η" => CategoryTheory.Adjunction.homEquiv
  (Scheme.Modules.pullbackPushforwardAdjunction σ) (M) (N) (𝟙 _)

variable {U V : X.Opens} {x y : X}

private theorem vanishes (s : Γ(ideal σ, U)) (t : Γ(P, U)) :
    (show Γ(X, U) from (inclusion σ).app U s) • t = 0 := by
  have he := congrArg (fun r : ideal σ ⟶ (Scheme.Modules.pushforward σ).obj (unit Y) =>
    r.app U s) (inclusion_evaluation σ)
  change σ.app U ((inclusion σ).app U s) = 0 at he
  change σ.app U ((inclusion σ).app U s) • (show Γ(N, σ ⁻¹ᵁ U) from t) = 0
  rw [he, zero_smul]

def derivative (hU : IsAffineOpen U) (hx : U ≤ (F x).originalOpen) :
    letI := actualAffineMapAlgebra (hU.fromSpec ≫ p)
    Ω[Γ(X, U)⁄R] →ₗ[Γ(X, U)] Γ(M, U) := by
  letI := actualAffineMapAlgebra (hU.fromSpec ≫ p)
  exact (actualCanonicalModuleAtlasLine_affineSectionEquiv F hU hx).symm.toLinearMap.comp
    ((F x).overlapCanonicalLine hU hx).fundamental

def onIdeal (hU : IsAffineOpen U) (hx : U ≤ (F x).originalOpen) :
    Γ(ideal σ, U) →ₗ[Γ(X, U)] Γ(P, U) := by
  letI := actualAffineMapAlgebra (hU.fromSpec ≫ p)
  let δ := D R Γ(X, U)
  let k := derivative F hU hx
  let i := ((inclusion σ).val.app (op U)).hom
  let q := ((η).val.app (op U)).hom
  refine { toFun := fun s => q (k (δ (i s))), map_add' := ?_, map_smul' := ?_ }
  · intro a b
    rw [map_add, map_add, map_add, map_add]
  intro r s
  rw [map_smul, RingHom.id_apply]
  change q (k (δ (r * (show Γ(X, U) from i s)))) = _
  rw [Derivation.leibniz, map_add, map_smul, map_smul, map_add, map_smul, map_smul]
  exact (congrArg (fun t : Γ(P,U) => r • (show Γ(P,U) from q (k (δ (i s)))) + t)
    (vanishes F σ s (q (k (δ r))))).trans (add_zero _)

theorem onIdeal_apply (hU : IsAffineOpen U) (hx : U ≤ (F x).originalOpen)
    (s : Γ(ideal σ, U)) :
    onIdeal F σ hU hx s = (η).app U
      (actualValuationAtlasDerivative F hU hx ((inclusion σ).app U s)) := rfl

end Adjunction

end WP.AlgebraicGeometry.MarkedCurves.Deligne
