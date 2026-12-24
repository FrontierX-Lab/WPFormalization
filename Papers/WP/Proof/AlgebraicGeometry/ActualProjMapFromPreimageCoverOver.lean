import Papers.WP.Proof.AlgebraicGeometry.ActualProjMapFromPreimageCover
import Papers.WP.Proof.AlgebraicGeometry.ActualGradedAwayZero
import Papers.WP.Proof.AlgebraicGeometry.GradedProjScalarPullback
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper

/-! Coefficients and finiteness for the actual morphism obtained on the inverse-image cover. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace HomogeneousLocalization
open WP.AlgebraicGeometry

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R A B ι : Type} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B]
    {G : ℕ → Submodule R A} {H : ℕ → Submodule R B} [GradedAlgebra G] [GradedAlgebra H]
    {X : Scheme.{0}} (q : X ⟶ Proj H) (f : G →+*ᵍ H)

private abbrev U (s : A) := q ⁻¹ᵁ Proj.basicOpen H (f s)
private abbrev π {C : Type} [CommRing C] [Algebra R C]
    (E : ℕ → Submodule R C) [GradedAlgebra E] := gradedProjToCoefficients E
private abbrev scalars {C : Type} [CommRing C] [Algebra R C]
    (E : ℕ → Submodule R C) [GradedAlgebra E] (s : C) : R →+* Away E s :=
  (fromZeroRingHom E _).comp (algebraMap R (E 0))

private theorem away_over {C : Type} [CommRing C] [Algebra R C]
    (E : ℕ → Submodule R C) [GradedAlgebra E] {n : ℕ} {r : C} (hr : r ∈ E n) (hn : 0 < n) :
    Proj.awayι E r hr hn ≫ π E = Spec.map (CommRingCat.ofHom (scalars E r)) := by
  unfold π gradedProjToCoefficients
  rw [← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
  rfl

private theorem chart_over (hBase : ∀ r, f (algebraMap R A r) = algebraMap R B r)
    {s : A} {d : ℕ} (hs : s ∈ G d) (hd : 0 < d) {W : X.Opens} (hW : W ≤ U q f s) :
    actualProjMapFromPreimageChart q f hs hd hW ≫ π G = W.ι ≫ q ≫ π H := by
  obtain ⟨l, hl, hk⟩ := exists_actualProjMapFromPreimageChart_lift q f hs hd hW
  have hCoeff :
      Spec.map (CommRingCat.ofHom (Away.map f s)) ≫ Spec.map (CommRingCat.ofHom (scalars G s)) =
        Spec.map (CommRingCat.ofHom (scalars H (f s))) := by
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    change Away.map f s (fromZeroRingHom G _ (algebraMap R (G 0) a)) =
      fromZeroRingHom H _ (algebraMap R (H 0) a)
    rw [actualAwayMap_fromZeroRingHom f hs]
    exact congrArg (fromZeroRingHom H _) (Subtype.ext (hBase a))
  rw [hk, ← Category.assoc W.ι, ← hl]
  simp only [Category.assoc, away_over]
  rw [hCoeff]

variable (s : ι → A) (d : ι → ℕ) (hs : ∀ i, s i ∈ G (d i)) (hd : ∀ i, 0 < d i)

set_option maxHeartbeats 950000 in
-- Test the over-base identity on the very same open cover used in the construction.
/-- The actual map formed on the inverse-image cover preserves the
original structure morphism to the affine coefficient base. -/
theorem actualProjMapFromPreimageCover_over (hBase : ∀ r, f (algebraMap R A r) = algebraMap R B r)
    (hCover : (⨆ i, U q f (s i)) = ⊤) (a : X ⟶ Proj G)
    (ha : ∀ i, (U q f (s i)).ι ≫ a = actualProjMapFromPreimageChart q f (hs i) (hd i) le_rfl) :
    a ≫ π G = q ≫ π H := by
  let C : X.OpenCover :=
    Scheme.Cover.mkOfCovers ι (fun i => (U q f (s i)).toScheme) (fun i => (U q f (s i)).ι)
      (by
        intro x
        have hx : x ∈ (⨆ i, U q f (s i)) := hCover.symm ▸ Opens.mem_top x
        obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
        exact ⟨i, ⟨⟨x, hi⟩, rfl⟩⟩)
      (fun _ => inferInstance)
  apply C.hom_ext
  intro i
  change (U q f (s i)).ι ≫ a ≫ π G = (U q f (s i)).ι ≫ q ≫ π H
  rw [← Category.assoc, ha i]
  exact chart_over q f hBase (hs i) (hd i) le_rfl

include hs hd in
/-- If the actual chosen target charts have affine inverse images and
the source is proper over the coefficients, the same morphism is finite. -/
theorem actualProjMapFromPreimageCover_isFinite {a : X ⟶ Proj G} [IsProper (a ≫ π G)]
    (hTarget : ∀ x : Proj G, ∃ i, x ∈ Proj.basicOpen G (s i))
    (hPre : ∀ i, a ⁻¹ᵁ Proj.basicOpen G (s i) = U q f (s i))
    (hAffine : ∀ i, IsAffineOpen (U q f (s i))) : IsFinite a := by
  let _ : IsSeparated (π G) := by unfold π gradedProjToCoefficients; infer_instance
  let _ : IsProper a := IsProper.of_comp a (π G)
  apply IsFinite.iff_isProper_and_isAffineHom.mpr
  refine ⟨inferInstance, isAffineHom_of_forall_exists_isAffineOpen a (fun x => ?_)⟩
  obtain ⟨i, hi⟩ := hTarget x
  exact ⟨Proj.basicOpen G (s i), hi, Proj.isAffineOpen_basicOpen G (s i) (hs i) (hd i),
    (hPre i).symm ▸ hAffine i⟩

end WP.AlgebraicGeometry.MarkedCurves
