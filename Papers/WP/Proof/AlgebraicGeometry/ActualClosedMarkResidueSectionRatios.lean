import Papers.WP.Proof.AlgebraicGeometry.ActualClosedMarkResidueSectionGenerator

/-! The actual finite mark ratios specialize to their exact residue
coordinates along the original Cartesian family. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.SectionConormal WP.Geometry.ModuleHomSheaf.UnitPullback

namespace WP.AlgebraicGeometry.MarkedCurves

local notation "pull" => actualMarkedLinePullSection

private theorem quotientHom_eq_of_postcomp {C : Type*} [Category C] {A B B' : C}
    (a₀ a₁ : A ⟶ B) (b₀ b₁ : A ⟶ B') (e : B ⟶ B')
    (h₀ : a₀ ≫ e = b₀) (h₁ : a₁ ≫ e = b₁) [IsIso a₀] [IsIso b₀] :
    b₁ ≫ inv b₀ = a₁ ≫ inv a₀ := by
  apply (cancel_mono b₀).mp
  calc
    _ = b₁ := (Category.assoc _ _ _).trans (by rw [IsIso.inv_hom_id, Category.comp_id])
    _ = a₁ ≫ e := h₁.symm
    _ = _ := by rw [← h₀, Category.assoc, IsIso.inv_hom_id_assoc]

private theorem rawRatio_congr {X Y : Scheme.{0}} {M : X.Modules} {f g : Y ⟶ X}
    (h : f = g) (t₀ t₁ : unit X ⟶ M) [IsIso (pull f t₀)] [IsIso (pull g t₀)] :
    unitCoefficient (pull f t₁ ≫ inv (pull f t₀)) =
      unitCoefficient (pull g t₁ ≫ inv (pull g t₀)) := by
  subst g
  rfl

variable {R : Type} [CommRing R] [IsLocalRing R]
private abbrev k := IsLocalRing.ResidueField R
private abbrev S := Spec (CommRingCat.of R)
private abbrev T := Spec (CommRingCat.of (k (R := R)))
private abbrev r := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))

set_option maxHeartbeats 1300000 in
-- The comparison uses the same original numerators, denominators, and Cartesian morphisms.
/-- The genuine affine ratio at the original residue mark is the image of
the same original mark ratio under the actual residue ring homomorphism. -/
theorem actualClosedMarkSectionRatio_eq_residue
    {X Y : Scheme.{0}} (σ : S (R := R) ⟶ X) (τ : T (R := R) ⟶ Y) (f : Y ⟶ X)
    (w : τ ≫ f = r (R := R) ≫ σ) {M : X.Modules} {N : Y.Modules}
    (e : (Scheme.Modules.pullback f).obj M ≅ N)
    (t₀ t₁ : unit X ⟶ M) (u₀ u₁ : unit Y ⟶ N)
    (h₀ : pull f t₀ ≫ e.hom = u₀) (h₁ : pull f t₁ ≫ e.hom = u₁)
    [IsIso (pull σ t₀)] [IsIso (pull τ u₀)] :
    actualMarkedLineRatio u₀ τ u₁ = IsLocalRing.residue R (actualMarkedLineRatio t₀ σ t₁) := by
  let P := Scheme.Modules.pullback τ
  let E := unitPullbackIso τ
  have hh (t : unit X ⟶ M) (u : unit Y ⟶ N) (h : pull f t ≫ e.hom = u) :
      pull τ (pull f t) ≫ P.map e.hom = pull τ u := by
    change (E.inv ≫ P.map (pull f t)) ≫ P.map e.hom = E.inv ≫ P.map u
    rw [Category.assoc, ← P.map_comp, h]
  let hτ := hh t₀ u₀ h₀
  have hGen : IsIso (pull τ (pull f t₀) ≫ P.map e.hom) :=
    hτ.symm ▸ inferInstanceAs (IsIso (pull τ u₀))
  let : IsIso (pull τ (pull f t₀)) := IsIso.of_isIso_comp_right _ (P.map e.hom)
  let : IsIso (pull (τ ≫ f) t₀) :=
    (actualMarkedLinePullSection_isIso_comp_iff f τ t₀).mp inferInstance
  let : IsIso (pull (r (R := R) ≫ σ) t₀) := w ▸ inferInstanceAs (IsIso (pull (τ ≫ f) t₀))
  have hA := quotientHom_eq_of_postcomp (pull τ (pull f t₀)) (pull τ (pull f t₁))
    (pull τ u₀) (pull τ u₁) (P.map e.hom) hτ (hh t₁ u₁ h₁)
  let C := (Scheme.Modules.pullbackComp τ f).hom.app M
  have hB := quotientHom_eq_of_postcomp (pull τ (pull f t₀)) (pull τ (pull f t₁))
    (pull (τ ≫ f) t₀) (pull (τ ≫ f) t₁) C
      (actualUnitSourceSection_pullbackComp τ f t₀) (actualUnitSourceSection_pullbackComp τ f t₁)
  have hRaw : unitCoefficient (pull τ u₁ ≫ inv (pull τ u₀)) =
      (r (R := R)).appTop (unitCoefficient (pull σ t₁ ≫ inv (pull σ t₀))) :=
    (congrArg unitCoefficient (hA.trans hB.symm)).trans
      ((rawRatio_congr w t₀ t₁).trans (actualMarkedLinePullSection_ratio_comp σ (r (R := R)) t₀ t₁))
  change (Scheme.ΓSpecIso (CommRingCat.of (k (R := R)))).hom
      (unitCoefficient (pull τ u₁ ≫ inv (pull τ u₀))) = _
  rw [hRaw]
  exact ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (IsLocalRing.residue R))) _

end WP.AlgebraicGeometry.MarkedCurves
