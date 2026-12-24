import Papers.WP.Proof.AlgebraicGeometry.ActualClutchGenus
import Papers.WP.Proof.AlgebraicGeometry.ActualReducedClosedUnionPushout
import Papers.WP.Proof.AlgebraicGeometry.PointedPrestableCartesian

/-! Arithmetic genus is additive for a union meeting at one rational point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Scheme.IdealSheafData
open TopologicalSpace
open WP.Geometry WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch

variable {K : Type} [Field K] {X Y Z : Scheme.{0}}
local notation "k" => Spec (CommRingCat.of K)
local notation "o" => IsLocalRing.closedPoint K

theorem intersection_iso (r : Z ⟶ k) (a : k ⟶ X) (b : k ⟶ Y)
    (i : X ⟶ Z) (j : Y ⟶ Z) [IsClosedImmersion i] [IsClosedImmersion j]
    (h : IsPullback a b i j) (ha : a ≫ i ≫ r = 𝟙 _) :
    ∃ e : k ≅ (i.ker ⊔ j.ker).subscheme, e.hom ≫ (i.ker ⊔ j.ker).subschemeι ≫ r = 𝟙 _ := by
  let I := i.ker
  let J := j.ker
  let u : X ≅ I.subscheme := asIso i.toImage
  let v : Y ≅ J.subscheme := asIso j.toImage
  have hi : u.hom ≫ I.subschemeι = i := i.toImage_imageι
  have hj : v.hom ≫ J.subschemeι = j := j.toImage_imageι
  have h₁ : IsPullback (a ≫ u.hom) (b ≫ v.hom) I.subschemeι J.subschemeι :=
    h.of_iso (Iso.refl _) u v (Iso.refl _) (by simp) (by simp) (by simp [hi]) (by simp [hj])
  let s := inclusion (le_sup_left : I ≤ I ⊔ J)
  let t := inclusion (le_sup_right : J ≤ I ⊔ J)
  have h₂ : IsPullback s t I.subschemeι J.subschemeι :=
    closedUnion_subschemeIntersection_isPullback I J
  let e := h₁.isoPullback ≪≫ h₂.isoPullback.symm
  have he : e.hom ≫ s = a ≫ u.hom := by
    rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, h₂.isoPullback_inv_fst,
      h₁.isoPullback_hom_fst]
  refine ⟨e, ?_⟩
  change e.hom ≫ (I ⊔ J).subschemeι ≫ r = _
  rw [← show s ≫ I.subschemeι = (I ⊔ J).subschemeι from inclusion_subschemeι _,
    Category.assoc, ← Category.assoc, he, Category.assoc, ← Category.assoc u.hom, hi, ha]

set_option maxHeartbeats 1300000 in
-- Compare actual closed sources with their images and transport native cohomology.
theorem native [IsReduced Z] {g d : ℕ} (p : X ⟶ k) (q : Y ⟶ k) (r : Z ⟶ k) [IsProper r]
    (a : k ⟶ X) (b : k ⟶ Y) (ha : a ≫ p = 𝟙 _)
    (i : X ⟶ Z) (j : Y ⟶ Z) [IsClosedImmersion i] [IsClosedImmersion j]
    (hi : i ≫ r = p) (hj : j ≫ r = q) (h : IsPullback a b i j)
    (hc : Set.range i ∪ Set.range j = Set.univ)
    (hp : PrestableFieldFibre p g) (hq : PrestableFieldFibre q d) :
    Module.Finite K (nativeStructureCohomology r 1) ∧
      Module.finrank K (nativeStructureCohomology r 1) = g + d := by
  let I := i.ker
  let J := j.ker
  let u : X ≅ I.subscheme := asIso i.toImage
  let v : Y ≅ J.subscheme := asIso j.toImage
  have hu : u.hom ≫ I.subschemeι = i := i.toImage_imageι
  have hv : v.hom ≫ J.subschemeι = j := j.toImage_imageι
  have hu' : u.inv ≫ p = I.subschemeι ≫ r := by
    rw [← hi, ← hu, Category.assoc, u.inv_hom_id_assoc]
  have hv' : v.inv ≫ q = J.subschemeι ≫ r := by
    rw [← hj, ← hv, Category.assoc, v.inv_hom_id_assoc]
  have hI := prestableFieldFibre_of_iso hp u.symm hu'
  have hJ := prestableFieldFibre_of_iso hq v.symm hv'
  let : Module.Finite K (nativeStructureCohomology (I.subschemeι ≫ r) 1) := hI.finiteH1
  let : Module.Finite K (nativeStructureCohomology (J.subschemeι ≫ r) 1) := hJ.finiteH1
  obtain ⟨e, he⟩ := intersection_iso r a b i j h (by rw [hi, ha])
  obtain ⟨hf, hg⟩ := genus_of_point r I J (closedUnion_ker_inf_eq_bot i j hc) e he
    hI.constants hJ.constants
  exact ⟨hf, hg.trans (congrArg₂ Nat.add hI.genus hJ.genus)⟩

end WP.AlgebraicGeometry.MarkedCurves.Clutch
