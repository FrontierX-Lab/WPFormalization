import Papers.WP.Proof.AlgebraicGeometry.ActualSectionPolynomialReduction

/-! Simultaneous polynomial jets for residue sections of a proper reduced curve. -/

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


variable [IsProper p] [IsReduced Y] [PerfectField (ResidueField V)]
include H

theorem residue_jet (s : Γ(Y,⊤)) :
    ∃ b : V[X], ∀ (W : X.Opens) (u : Γ(X,W)),
      Y.presheaf.map (homOfLE (show g ⁻¹ᵁ W ≤ ⊤ from le_top)).op s = g.app W u →
      g.app W (b.eval₂ (coeff q W) u) = 0 ∧
      g.app W ((derivative b).eval₂ (coeff q W) u) = 1 := by
  let : Algebra (ResidueField V) Γ(Y,⊤) := (coeff p ⊤).toAlgebra
  have h : (coeff p ⊤).IsIntegral := by
    have e : affineGroundConstants p ⊤ = affineGroundConstantsTop p :=
      congrArg (fun w => (Scheme.ΓSpecIso (CommRingCat.of (ResidueField V))).inv ≫ w)
        p.appLE_eq_app
    rw [coeff,e]
    apply RingHom.isIntegral_respectsIso.2
      (e := (Scheme.ΓSpecIso (CommRingCat.of (ResidueField V))).symm.commRingCatIsoToRingEquiv)
    exact isIntegral_appTop_of_universallyClosed p
  obtain ⟨b,hb,hd⟩ := polynomial_jet (residue V) residue_surjective s (h s)
  change (b.map (residue V)).eval₂ (coeff p ⊤) s = 0 at hb
  change ((derivative b).map (residue V)).eval₂ (coeff p ⊤) s = 1 at hd
  refine ⟨b,?_⟩
  intro W u hu
  rw [app_eval H,app_eval H,← hu,← restrict_eval,← restrict_eval,hb,hd,map_zero,map_one]
  exact ⟨rfl,rfl⟩

theorem residue_section (U : Bool → X.Opens) (hU : iSup U = ⊤)
    (u : (sheaf q).obj.obj (op (U false)) × (sheaf q).obj.obj (op (U true)))
    (hz : g.app (U false ⊓ U true) (actualTwoOpenDifference (sheaf q) U u) = 0) :
    ∃ b : V[X],
      g.app (U false) (b.eval₂ (coeff q (U false)) u.1) = 0 ∧
      g.app (U true) (b.eval₂ (coeff q (U true)) u.2) = 0 ∧
      g.app (U false ⊓ U true) ((derivative b).eval₂ (coeff q (U false ⊓ U true))
        (X.presheaf.map (homOfLE (show U false ⊓ U true ≤ U true from inf_le_right)).op u.2))
        = 1 := by
  let T := fun i => g ⁻¹ᵁ U i
  let z : (sheaf p).obj.obj (op (T false)) × (sheaf p).obj.obj (op (T true)) :=
    (g.app (U false) u.1, g.app (U true) u.2)
  let W := U false ⊓ U true
  let a := homOfLE (show W ≤ U false from inf_le_left)
  let b := homOfLE (show W ≤ U true from inf_le_right)
  have e : actualTwoOpenDifference (sheaf p) T z = 0 := by
    change g.app W (X.presheaf.map b.op u.2 - X.presheaf.map a.op u.1) = 0 at hz
    rw [map_sub] at hz
    have ea := ConcreteCategory.congr_hom (g.naturality a.op) u.1
    have eb := ConcreteCategory.congr_hom (g.naturality b.op) u.2
    exact (congrArg₂ (· - ·) eb.symm ea.symm).trans hz
  obtain ⟨s,h₀,h₁⟩ := exists_topSection_of_actualTwoOpenDifference_zero (sheaf p) T
    (g.iSup_preimage_eq_top hU) e
  obtain ⟨f,hf⟩ := residue_jet H s
  refine ⟨f,(hf _ _ h₀).1,(hf _ _ h₁).1,?_⟩
  rw [← restrict_eval]
  exact (ConcreteCategory.congr_hom (g.naturality b.op)
      ((derivative f).eval₂ (coeff q (U true)) u.2)).trans
    (by rw [CommRingCat.comp_apply,(hf _ _ h₁).2,map_one])
end WP.AlgebraicGeometry.MarkedCurves.Clutch.NodalProjection
