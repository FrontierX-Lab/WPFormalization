import Papers.WP.Proof.AlgebraicGeometry.ActualProperResidueJet

/-! Freeness of the finite two-affine cokernel over a valuation ring of arbitrary rank. -/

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

theorem free_residue (U : Bool → X.Opens) (hU : iSup U = ⊤)
    (hA : ∀ i, IsAffineOpen (U i)) (hW : IsAffineOpen (U false ⊓ U true))
    [Module.IsTorsionFree V ((sheaf q).obj.obj (op (U false ⊓ U true)))]
    [Module.FinitePresentation V ((sheaf q).obj.obj (op (U false ⊓ U true)) ⧸
      (actualTwoOpenDifference (sheaf q) U).range)] :
    Module.Free V ((sheaf q).obj.obj (op (U false ⊓ U true)) ⧸
      (actualTwoOpenDifference (sheaf q) U).range) := by
  apply free_of_shortens
  apply shortens_cokernel
  intro a ha u z hu
  let W := U false ⊓ U true
  have he : g.app W (actualTwoOpenDifference (sheaf q) U u) = 0 := by
    have hc : g.app W (coeff q W a) = coeff p (g ⁻¹ᵁ W) (residue V a) :=
      ConcreteCategory.congr_hom (affineGroundConstants_app q p g H.w W) a
    rw [hu,coeff_smul,map_mul,hc,(residue_eq_zero_iff _).mpr ha,map_zero,zero_mul]
  obtain ⟨b,h₀,h₁,h₂⟩ := residue_section H U hU u he
  let x := X.presheaf.map (homOfLE (show W ≤ U true from inf_le_right)).op u.2
  let y := X.presheaf.map (homOfLE (show W ≤ U false from inf_le_left)).op u.1
  obtain ⟨e,he'⟩ := eval₂_difference (coeff q W) x y b
  let v : Γ(X,W) := (show Γ(X,W) from z) * ((derivative b).eval₂ (coeff q W) x + (x - y) * e)
  let w₀ := b.eval₂ (coeff q (U false)) u.1
  let w₁ := b.eval₂ (coeff q (U true)) u.2
  refine ⟨(w₀,w₁),v,?_,affine_zero H W hW _ ?_,?_⟩
  · obtain ⟨c,hc,r,hr⟩ := factor_maximal (affine_zero H _ (hA false) w₀ h₀)
    obtain ⟨d,hd,s,hs⟩ := factor_maximal (affine_zero H _ (hA true) w₁ h₁)
    rw [hr,hs,show (c • r,d • s) = c • (r,(0 : (sheaf q).obj.obj (op (U true)))) +
      d • ((0 : (sheaf q).obj.obj (op (U false))),s) by ext <;> simp]
    exact Submodule.add_mem _ (Submodule.smul_mem_smul hc Submodule.mem_top)
      (Submodule.smul_mem_smul hd Submodule.mem_top)
  · change g.app W (v - (show Γ(X,W) from z)) = 0
    change g.app W ((derivative b).eval₂ (coeff q W) x) = 1 at h₂
    change g.app W (x - y) = 0 at he
    unfold v
    rw [map_sub,map_mul,map_add,h₂,map_mul,he,zero_mul,add_zero,mul_one,sub_self]
  rw [coeff_smul] at hu ⊢
  change x - y = coeff q W a * _ at hu
  change X.presheaf.map (homOfLE (show W ≤ U true from inf_le_right)).op
      (b.eval₂ (coeff q (U true)) u.2) -
    X.presheaf.map (homOfLE (show W ≤ U false from inf_le_left)).op
      (b.eval₂ (coeff q (U false)) u.1) = coeff q W a * v
  rw [restrict_eval,restrict_eval,he']
  unfold v
  rw [hu,mul_assoc]
end WP.AlgebraicGeometry.MarkedCurves.Clutch.NodalProjection
