import Papers.WP.Proof.AlgebraicGeometry.ActualValuedAffineContractionCohomology

/-! Separating marked sections over valuation rings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial TopologicalSpace
open WP.Geometry WP.AlgebraicGeometry.UniversalSmoothing
open scoped WP.Geometry.RelativeP1 WP.AlgebraicGeometry.UniversalSmoothing.BaseChange
  WP.AlgebraicGeometry.UniversalSmoothing.ActualOverlaps

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree

variable {R : Type} [CommRing R] {S T U V W Y Z : Scheme.{0}}
local notation "B" => Spec (CommRingCat.of R)
local notation "A" => Spec (CommRingCat.of (Polynomial R))

open WP.AlgebraicGeometry.ProjectiveH1 WP.AlgebraicGeometry.CurveGenus
open WP.AlgebraicGeometry.AffineH1 WP.Geometry.RelativeP1 ConicContraction
open Opposite

set_option maxHeartbeats 1000000 in
-- Transfer all sections of the pair through the actual open image isomorphisms.
/-- Two compatible regular functions on charts covering a scheme glue. -/
theorem glue (q : S ⟶ Spec (CommRingCat.of R)) (i : T ⟶ S) (j : U ⟶ S)
    [IsOpenImmersion i] [IsOpenImmersion j] {f : V ⟶ T} {g : V ⟶ U}
    (H : IsPullback f g i j) (hc : ∀ x, x ∈ Set.range i ∨ x ∈ Set.range j)
    (a : Γ(T, ⊤)) (b : Γ(U, ⊤)) (h : f.appTop a = g.appTop b) :
    ∃ s : Γ(S, ⊤), i.appTop s = a := by
  have : IsOpenImmersion f := by rw [← H.isoPullback_hom_fst]; infer_instance
  have : IsOpenImmersion g := by rw [← H.isoPullback_hom_snd]; infer_instance
  have hr : i.opensRange ⊓ j.opensRange = (f ≫ i).opensRange := by
    have aux (u v : V ⟶ T) [IsOpenImmersion u] [IsOpenImmersion v] (h : u = v) :
        u.opensRange = v.opensRange := by subst v; rfl
    rw [Scheme.Hom.opensRange_comp, aux _ _ H.isoPullback_hom_fst.symm,
      Scheme.Hom.opensRange_comp_of_isIso, Scheme.Hom.opensRange_pullbackFst,
      Scheme.Hom.image_preimage_eq_opensRange_inf]
  let O (d : Bool) := if d then j.opensRange else i.opensRange
  have ho : iSup O = ⊤ := by
    apply top_unique
    intro x _
    exact (hc x).elim (fun h => Opens.mem_iSup.mpr ⟨false,h⟩)
      (fun h => Opens.mem_iSup.mpr ⟨true,h⟩)
  let F := affineGroundStructureModuleSheaf q
  let l := (IsOpenImmersion.ΓIsoTop i).hom a
  let r := (IsOpenImmersion.ΓIsoTop j).hom b
  have hx : actualTwoOpenDifference F O (l,r) = 0 := by
    apply sub_eq_zero.mpr
    suffices aux : ∀ (J : S.Opens) (_ : J = (f ≫ i).opensRange)
        (hi : J ≤ i.opensRange) (hj : J ≤ j.opensRange),
        S.presheaf.map (homOfLE hj).op r = S.presheaf.map (homOfLE hi).op l from
      aux _ hr inf_le_left inf_le_right
    intro J hJ hi hj
    subst J
    apply (IsOpenImmersion.ΓIsoTop (f ≫ i)).symm.commRingCatIsoToRingEquiv.injective
    exact (image_sections_eq g j _ H.w.symm hj b).trans
      (h.symm.trans (image_sections_eq f i _ rfl hi a).symm)
  obtain ⟨s,hs,_⟩ := exists_topSection_of_actualTwoOpenDifference_zero F O ho hx
  refine ⟨s,?_⟩
  have hres : S.presheaf.map (homOfLE (show i.opensRange ≤ ⊤ from le_top)).op ≫
      (IsOpenImmersion.ΓIsoTop i).inv = i.appTop := by
    rw [imageSections_inv, Scheme.Hom.map_appLE]
    exact i.appLE_eq_app (U := ⊤)
  rw [← hres]
  change S.presheaf.map (homOfLE (show i.opensRange ≤ ⊤ from le_top)).op s =
    (IsOpenImmersion.ΓIsoTop i).hom a at hs
  exact (congrArg (IsOpenImmersion.ΓIsoTop i).inv hs).trans (Iso.hom_inv_id_apply _ _)

end WP.AlgebraicGeometry.MarkedCurves.SepTree
