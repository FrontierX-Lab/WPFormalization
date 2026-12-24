import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetTailRestriction
import Papers.WP.Proof.AlgebraicGeometry.ActualValuedRetainedSections
import Papers.WP.Proof.AlgebraicGeometry.ActualStableFiniteDiagonal

/-! Extend a comparison over a valuation ring while retaining its generic total map. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Fibre

open Tail SepTree.Cutting

namespace Trait

variable {R K : Type} [CommRing R] [IsDomain R] [ValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]

local notation "S" => Spec (CommRingCat.of R)
local notation "η" => Spec.algebraMap R K

open MarkedParameter

theorem extend (hr : 2 < 2 * g + n) (r : S ⟶ k)
    {F G : StableMarkedCurveFamily (S) g n}
    (a : cartesianStableFamily F (η) ⟶ cartesianStableFamily G (η)) :
    ∃ b : F ⟶ G, pullback.fst F.prestable.projection (η) ≫ b.iso.hom =
      a.iso.hom ≫ pullback.fst G.prestable.projection (η) := by
  obtain ⟨Y,⟨e⟩,hy,_,_,_⟩ := exists_actualStableFiniteDiagonal F G r hr
  let t : Over.mk (η) ⟶ Y := e.homEquiv.symm a
  have ht : read e t = a := e.homEquiv.apply_symm_apply _
  obtain ⟨u,⟨hu,he⟩,_⟩ := StableReal.proper_section Y.hom t.left (Over.w t)
  let z : Over.mk (𝟙 (S)) ⟶ Y := Over.homMk u hu
  let f := F.prestable.projection
  let q := G.prestable.projection
  let b := (cartesianStableFamilyIdentity.app F).inv ≫ read e z ≫
    (cartesianStableFamilyIdentity.app G).hom
  have hb : pullback.fst f (𝟙 (S)) ≫ b.iso.hom =
      (read e z).iso.hom ≫ pullback.fst q (𝟙 (S)) := by
    change pullback.fst f _ ≫ inv (pullback.fst f _) ≫ _ = _
    rw [IsIso.hom_inv_id_assoc]
    rfl
  have hm : pullback.fst f (η) ≫ inv (pullback.fst f (𝟙 (S))) ≫ restriction f z =
      restriction f t := by
    apply pullback.hom_ext
    · rw [Category.assoc,Category.assoc,restriction_fst,restriction_fst]
      change _ ≫ inv (pullback.fst f (𝟙 (S))) ≫ pullback.fst f (𝟙 (S)) =
        pullback.fst f (η)
      rw [IsIso.inv_hom_id,Category.comp_id]
    have hq : inv (pullback.fst f (𝟙 (S))) ≫ pullback.snd f (𝟙 (S)) = f := by
      rw [← Category.comp_id (pullback.snd _ _), ← pullback.condition, IsIso.inv_hom_id_assoc]
    rw [Category.assoc, Category.assoc, restriction_snd,restriction_snd]
    change pullback.fst f (η) ≫ inv (pullback.fst f (𝟙 (S))) ≫ pullback.snd f (𝟙 (S)) ≫ u =
      pullback.snd f (η) ≫ t.left
    rw [← Category.assoc (inv _), hq,← Category.assoc, pullback.condition, Category.assoc]
    exact congrArg (pullback.snd _ _ ≫ ·) he
  refine ⟨b,?_⟩
  have hrz : restriction f z ≫ diagonalRightMap F G e = pullback.fst f (𝟙 (S)) ≫ b.iso.hom :=
    (read_formula e z).symm.trans hb.symm
  rw [← ht,read_formula,← hm,Category.assoc,Category.assoc,hrz,IsIso.inv_hom_id_assoc]


end Trait

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
