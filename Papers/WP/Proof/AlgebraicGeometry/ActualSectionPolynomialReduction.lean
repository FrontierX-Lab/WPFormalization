import Papers.WP.Proof.AlgebraicGeometry.ActualResiduePolynomialJet

/-! Reduction of polynomial expressions in actual affine sections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.NodalProjection

open IsLocalRing

open Opposite TopologicalSpace TensorProduct Polynomial
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.CurveGenus

variable {V : Type} [CommRing V] [IsDomain V] [ValuationRing V] {X Y : Scheme.{0}}
  {q : X ⟶ Spec (CommRingCat.of V)} {p : Y ⟶ Spec (CommRingCat.of (ResidueField V))}
  {g : Y ⟶ X} (H : IsPullback g p q (Spec.algebraMap V (ResidueField V)))


abbrev sheaf {R : Type} [CommRing R] {Z : Scheme.{0}} (r : Z ⟶ Spec (CommRingCat.of R)) :=
  (affineGroundModuleSheafFunctor r).obj (SheafOfModules.unit Z.ringCatSheaf)

abbrev coeff {R : Type} [CommRing R] {Z : Scheme.{0}}
    (r : Z ⟶ Spec (CommRingCat.of R)) (U : Z.Opens) : R →+* Γ(Z,U) :=
  (affineGroundConstants r U).hom

theorem coeff_smul {R : Type} [CommRing R] {Z : Scheme.{0}}
    (r : Z ⟶ Spec (CommRingCat.of R)) (U : Z.Opens) (t : R)
    (z : (sheaf r).obj.obj (op U)) :
    t • z = coeff r U t * (show Γ(Z,U) from z) := by
  rw [affineGroundModuleSheafFunctor_smul]
  rfl

include H in
theorem affine_zero (U : X.Opens) (hU : IsAffineOpen U)
    (z : (sheaf q).obj.obj (op U)) (hz : g.app U z = 0) :
    z ∈ maximalIdeal V • (⊤ : Submodule V ((sheaf q).obj.obj (op U))) := by
  let : Algebra V Γ(X,U) := (coeff q U).toAlgebra
  let : Algebra (ResidueField V) Γ(Y,g ⁻¹ᵁ U) := (coeff p _).toAlgebra
  have hm : (show Γ(X,U) from z) ∈ maximalIdeal V • (⊤ : Submodule V Γ(X,U)) := by
    rw [← LinearMap.ker_tensorProductMk Γ(X,U) (I := maximalIdeal V)]
    change (1 : ResidueField V) ⊗ₜ[V] (show Γ(X,U) from z) = 0
    apply (affineSectionTensorEquiv H U hU).injective
    rw [affineSectionTensorEquiv_tmul,hz,mul_zero,map_zero]
  obtain ⟨a,ha,w,hw⟩ := factor_maximal hm
  have he : z = a • (show (sheaf q).obj.obj (op U) from w) := by
    rw [coeff_smul]
    exact hw
  rw [he]
  exact Submodule.smul_mem_smul ha Submodule.mem_top

theorem restrict_eval {R : Type} [CommRing R] {Z : Scheme.{0}}
    (r : Z ⟶ Spec (CommRingCat.of R)) {U W : Z.Opens} (h : W ≤ U)
    (u : Γ(Z,U)) (b : Polynomial R) :
    Z.presheaf.map (homOfLE h).op (b.eval₂ (coeff r U) u) =
      b.eval₂ (coeff r W) (Z.presheaf.map (homOfLE h).op u) := by
  have hc : (Z.presheaf.map (homOfLE h).op).hom.comp (coeff r U) = coeff r W :=
    congrArg CommRingCat.Hom.hom (affineGroundConstants_restrict r h)
  exact (hom_eval₂ b _ (Z.presheaf.map (homOfLE h).op).hom _).trans (by rw [hc])

include H in
theorem app_eval (U : X.Opens) (u : Γ(X,U)) (b : V[X]) :
    g.app U (b.eval₂ (coeff q U) u) =
    (b.map (residue V)).eval₂ (coeff p (g ⁻¹ᵁ U)) (g.app U u) := by
  have hc : (g.app U).hom.comp (coeff q U) = (coeff p _).comp (residue V) :=
    congrArg CommRingCat.Hom.hom (affineGroundConstants_app q p g H.w U)
  exact (hom_eval₂ b _ (g.app U).hom _).trans (by rw [eval₂_map,hc])
end WP.AlgebraicGeometry.MarkedCurves.Clutch.NodalProjection
