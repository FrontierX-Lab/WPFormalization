import Papers.WP.Proof.AlgebraicGeometry.ActualRealRelabelPairs
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFullInclusion

/-! Each copy includes fully and meets every isomorphism class, including stabilizers. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

open WP.Geometry.Cohomology

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Relabel

local notation "ground" => Spec (CommRingCat.of ℂ)
variable {g n d : ℕ} {ι : Type} {Y : ι → Family g n}



variable (σ : Equiv.Perm (Fin n)) {P : Pieces Y d} (R : P.Pairs)
    (h : StableMarkedFamilyOver.chartAtlas Y) (hr : 2 < 2 * g + n)

def hom (D F : StableMarkedCurveFamily ground g n) :
    (D ⟶ F) ≃ (relabelStableFamily D σ ⟶ relabelStableFamily F σ) where
  toFun := (relabelStableFamilyFunctor σ).map
  invFun a := ⟨a.iso, a.hom_over, fun j => by
    have e := a.marks (σ.symm j)
    change D.prestable.marks (σ (σ.symm j)) ≫ a.iso.hom =
      F.prestable.marks (σ (σ.symm j)) at e
    rwa [σ.apply_symm_apply] at e⟩
  left_inv _ := MarkedFamilyIso.ext_iso rfl
  right_inv _ := MarkedFamilyIso.ext_iso rfl

theorem full (b : Bool) :
    Pieces.FullInclusion R (pairs σ R h hr) (inclusion σ R h hr b) := by
  refine ⟨fun _ => rfl, fun _ => rfl, ?_, ?_⟩
  · intro i j x y _ _
    exact ⟨hom (labels σ b) (P.curve i x) (P.curve j y)⟩
  · intro j y _
    let D := (charts σ P).curve j y
    let τ := labels σ b
    obtain ⟨i, x, hx, ⟨f⟩⟩ := P.covers h (relabelStableFamily D τ.symm)
    refine ⟨i, x, hx, ⟨?_⟩⟩
    exact (relabelStableFamily_cancel D τ.symm).inv ≫
      (relabelStableFamilyFunctor τ).map f

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Relabel
