import Papers.WP.Proof.External.Classical.ActualOnePointNefFromSections

/-! A functorial positive tower retaining the actual restriction maps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations.NativeCuts


variable {T : Scheme.{0}} (L : T.Modules)

private theorem twistMap_comp {A B C : T.Modules} (f : A ⟶ B) (g : B ⟶ C) :
    twistMap L (f ≫ g) = twistMap L f ≫ twistMap L g := by
  ext U t
  change Scheme.Modules.Hom.app (twistMap L (f ≫ g)) U t =
    Scheme.Modules.Hom.app (twistMap L g) U (Scheme.Modules.Hom.app (twistMap L f) U t)
  rw [twistMap_app, twistMap_app, twistMap_app, Category.assoc]
  rfl

/-- One positive twist. -/
def lineStep : T.Modules ⥤ T.Modules where
  obj := lineTwist L
  map := twistMap (lineDual L)
  map_id A := by
    ext U t
    change Scheme.Modules.Hom.app (twistMap (lineDual L) (𝟙 A)) U t = t
    rw [twistMap_app]
    exact Category.comp_id _
  map_comp f g := twistMap_comp _ f g

instance : (lineStep L).PreservesZeroMorphisms where
  map_zero A B := by
    ext U t
    change Scheme.Modules.Hom.app (twistMap (lineDual L) (0 : A ⟶ B)) U t =
      (0 : HomSection T (lineDual L) B U)
    rw [twistMap_app]
    exact comp_zero

/-- The rightmost step is applied to every arrow of a restriction square. -/
def powerStep : ℕ → T.Modules ⥤ T.Modules
  | 0 => 𝟭 _
  | j + 1 => lineStep L ⋙ powerStep j

instance (j : ℕ) : (powerStep L j).PreservesZeroMorphisms := by
  induction j with
  | zero => rw [powerStep]; infer_instance
  | succ j ih => rw [powerStep]; infer_instance

variable {κ : Type} (P : κ → T.Opens) (hP : iSup P = ⊤)
    (G : ∀ i, L.over (P i) ≅ SheafOfModules.unit (T.ringCatSheaf.over (P i)))

include hP G in
theorem powerStep_shortExact (j : ℕ) (S : ShortComplex T.Modules) (h : S.ShortExact) :
    (S.map (powerStep L j)).ShortExact := by
  induction j generalizing S with
  | zero => exact h
  | succ j ih =>
    exact ih (S.map (lineStep L)) (twistMap_shortExact (lineDual L) P hP (lineDualFrame L P G) S h)

include hP G in
theorem powerStep_mono {A B : T.Modules} (f : A ⟶ B) [Mono f] (j : ℕ) :
    Mono ((powerStep L j).map f) := by
  let S := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
  have hs : S.ShortExact := { exact := ShortComplex.exact_cokernel f }
  exact (powerStep_shortExact L P hP G j S hs).mono_f

include hP G in
theorem powerStep_point {K : Type} [Field K] {q : T ⟶ Spec (CommRingCat.of K)}
    (C : SurfacePointCut q) (j : ℕ) :
    Nonempty ((powerStep L j).obj (pointSheaf C) ≅ pointSheaf C) := by
  induction j with
  | zero => exact ⟨Iso.refl _⟩
  | succ j ih =>
    obtain ⟨e⟩ := point_twist_iso (lineDual L) P hP (lineDualFrame L P G) C
    exact ⟨(powerStep L j).mapIso e ≪≫ ih.some⟩

local notation "Q" => columnPower L P G

/-- Identify every term of the tower with the project's framed line power. -/
def powerStep_iso (A : T.Modules) (j : ℕ) (h : iSup P = ⊤) :
    (powerStep (Q 1) j).obj A ≅ lineTwist (Q j) A := by
  induction j generalizing A with
  | zero => exact (unitSourceIso T (unitSourceIso T (columnPower_zero L P G h) (unit T)) A).symm
  | succ j ih => exact ih _ ≪≫ lineTwist_add L P G h A j 1

end WP.NefFoundations.NativeCuts
