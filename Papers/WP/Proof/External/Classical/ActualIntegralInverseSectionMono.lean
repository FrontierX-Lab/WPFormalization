import Papers.WP.Proof.External.Classical.ActualInverseSectionIdeal
import Papers.WP.Proof.AlgebraicGeometry.ActualSingleFrameCoefficientDetection

/-! Nonzero sections of the dual line embed the inverse line in the structure sheaf. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations

open NativeCuts


variable {K : Type} [Field K] {A : Type} [CommRing A] [Algebra ℝ A]
    {W : Scheme.{0}} {q : W ⟶ Spec (CommRingCat.of K)}

open WP.Geometry.ModuleHomSheaf.LineFrame

variable {L : W.Modules}

variable [IsIntegral W] [IsNoetherian W]

/-- On a nonempty trivializing chart the arrow multiplies by a nonzero coefficient. -/
theorem inverse_section_on_frame (hl : HasUnitFrames L) (s : L ⟶ unit W) (hs : s ≠ 0)
    (V : W.Opens) [Nonempty V] (e : L.over V ≅ (unit W).over V) :
    Function.Injective (Scheme.Modules.Hom.app s V) := by
  let E := (actualOpenFrameSections e le_rfl).symm
  let c : Γ(W, V) := Scheme.Modules.Hom.app s V (E 1)
  have hc : c ≠ 0 := by
    intro h
    obtain ⟨O, hO, _, ⟨F⟩⟩ := hl.affine_cover
    obtain ⟨x, hx⟩ := Classical.choice (inferInstance : Nonempty V)
    apply hs
    exact actualSingleFrameMorphism_eq_zero_of_coefficient_zero V
      (V.isOpen.dense ⟨x, hx⟩) e (Iso.refl ((unit W).over V)) O hO
      (fun i => (actualOpenFrame_pullbackIso (F i)).symm)
      (fun i => (actualOpenFrame_pullbackIso (Iso.refl ((unit W).over (O i)))).symm) s h
  have hm (r : Γ(W, V)) : Scheme.Modules.Hom.app s V (E r) = r * c := by
    have h : E r = r • E 1 := by rw [← E.map_smul, smul_eq_mul, mul_one]
    rw [h]
    exact (s.val.app (op V)).hom.map_smul r (E 1)
  intro x y hxy
  obtain ⟨r, rfl⟩ := E.surjective x
  obtain ⟨t, rfl⟩ := E.surjective y
  rw [hm, hm] at hxy
  exact congrArg E (mul_right_cancel₀ hc hxy)

/-- Any nonzero section of the dual is regular on an integral scheme. -/
theorem inverse_section_mono (hl : HasUnitFrames L) (s : L ⟶ unit W) (hs : s ≠ 0) : Mono s := by
  constructor
  intro A f g h
  apply schemeHom_ext_apply
  intro V z
  let D := (SheafOfModules.toSheaf W.ringCatSheaf).obj L
  apply TopCat.Presheaf.IsSheaf.section_ext D.property (U := op V)
  intro x hx
  obtain ⟨U, hu, ⟨e⟩⟩ := hl x
  let _ : Nonempty (V ⊓ U : W.Opens) := ⟨⟨x, hx, hu⟩⟩
  let b := actualOpenFrame_restrict (show V ⊓ U ≤ U from inf_le_right) e
  let k := (homOfLE (show V ⊓ U ≤ V from inf_le_left)).op
  refine ⟨V ⊓ U, inf_le_left, ⟨hx, hu⟩, ?_⟩
  apply inverse_section_on_frame hl s hs _ b
  refine (PresheafOfModules.naturality_apply s.val k _).trans ?_
  refine Eq.trans ?_ (PresheafOfModules.naturality_apply s.val k _).symm
  exact congrArg (fun u : A ⟶ unit W => (unit W).val.map k (u.val.app (op V) z)) h

end WP.NefFoundations
