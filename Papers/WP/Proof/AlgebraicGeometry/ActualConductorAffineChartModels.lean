import Papers.WP.Proof.AlgebraicGeometry.ActualAffineConductorSchemeSectionDescent

/-! An actual Cartesian model of an affine conductor chart transports
its exact structure section pullback to the original affine chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {A : Type} [CommRing A] (T : Type) [CommRing T] [Algebra A T]

private abbrev X := Spec (CommRingCat.of A)
private abbrev XT := Spec (CommRingCat.of T)
private abbrev chart := Spec.map (CommRingCat.ofHom (algebraMap A T))

variable {W N D : Scheme.{0}} (a : W ⟶ N) (b : W ⟶ D)
  (f : N ⟶ X (A := A)) (g : D ⟶ X (A := A)) (h : a ≫ f = b ≫ g)

/-- An exact scheme model of the original affine conductor chart,
retaining all its original maps and Cartesian structure. -/
structure ActualConductorAffineChartModel where
  W' : Scheme.{0}
  N' : Scheme.{0}
  D' : Scheme.{0}
  a' : W' ⟶ N'
  b' : W' ⟶ D'
  f' : N' ⟶ XT T
  g' : D' ⟶ XT T
  n : N' ⟶ N
  d : D' ⟶ D
  w : W' ⟶ W
  normPullback : IsPullback n f' f (chart T)
  origPullback : IsPullback d g' g (chart T)
  condPullback : IsPullback w (a' ≫ f') (a ≫ f) (chart T)
  condNorm : a' ≫ n = w ≫ a
  condOrig : b' ≫ d = w ≫ b
  condSquare : a' ≫ f' = b' ≫ g'

variable (F : ActualConductorAffineChartModel T a b f g)

private abbrev fT := actualAffineConductorChartMap T f (𝟙 _) f (Category.comp_id f)
private abbrev gT := actualAffineConductorChartMap T g (𝟙 _) g (Category.comp_id g)
private abbrev aT := actualAffineConductorChartMap T (a ≫ f) f a rfl
private abbrev bT := actualAffineConductorChartMap T (a ≫ f) g b h.symm
private abbrev baseX : XT T ≅ pullback (𝟙 (X (A := A))) (chart T) :=
  (show IsPullback (chart T) (𝟙 (XT T)) (𝟙 (X (A := A))) (chart T) from
    IsPullback.of_id_fst.flip).isoPullback

private theorem fChartIso_over :
    F.normPullback.isoPullback.hom ≫ fT T f = F.f' ≫ (baseX T).hom := by
  apply pullback.hom_ext
  · simp only [fT, actualAffineConductorChartMap, Category.assoc, pullback.lift_fst,
      IsPullback.isoPullback_hom_fst_assoc, baseX, IsPullback.isoPullback_hom_fst]
    exact F.normPullback.w
  · simp only [fT, actualAffineConductorChartMap, Category.assoc, pullback.lift_snd,
      IsPullback.isoPullback_hom_snd, baseX, IsPullback.isoPullback_hom_snd, Category.comp_id]

private theorem gChartIso_over :
    F.origPullback.isoPullback.hom ≫ gT T g = F.g' ≫ (baseX T).hom := by
  apply pullback.hom_ext
  · simp only [gT, actualAffineConductorChartMap, Category.assoc, pullback.lift_fst,
      IsPullback.isoPullback_hom_fst_assoc, baseX, IsPullback.isoPullback_hom_fst]
    exact F.origPullback.w
  · simp only [gT, actualAffineConductorChartMap, Category.assoc, pullback.lift_snd,
      IsPullback.isoPullback_hom_snd, baseX, IsPullback.isoPullback_hom_snd, Category.comp_id]

private theorem aChartIso_over : F.condPullback.isoPullback.hom ≫ aT T a f =
    F.a' ≫ F.normPullback.isoPullback.hom := by
  apply pullback.hom_ext
  · simp only [aT, actualAffineConductorChartMap, Category.assoc, pullback.lift_fst,
      IsPullback.isoPullback_hom_fst, IsPullback.isoPullback_hom_fst_assoc]
    exact F.condNorm.symm
  · simp only [aT, actualAffineConductorChartMap, Category.assoc, pullback.lift_snd,
      IsPullback.isoPullback_hom_snd]

private theorem bChartIso_over : F.condPullback.isoPullback.hom ≫ bT T a b f g h =
    F.b' ≫ F.origPullback.isoPullback.hom := by
  apply pullback.hom_ext
  · simp only [bT, actualAffineConductorChartMap, Category.assoc, pullback.lift_fst,
      IsPullback.isoPullback_hom_fst, IsPullback.isoPullback_hom_fst_assoc]
    exact F.condOrig.symm
  · simp only [bT, actualAffineConductorChartMap, Category.assoc, pullback.lift_snd,
      IsPullback.isoPullback_hom_snd]
    exact F.condSquare

private abbrev isoSections {Y Z : Scheme.{0}} (E : Y ≅ Z) : Γ(Z, ⊤) ≅ Γ(Y, ⊤) :=
  asIso E.hom.appTop

private theorem isoSections_natural {Y Z Y' Z' : Scheme.{0}}
    (E : Y' ≅ Y) (F : Z' ≅ Z) (v : Y ⟶ Z) (v' : Y' ⟶ Z') (h : E.hom ≫ v = v' ≫ F.hom) :
    (isoSections F).hom ≫ v'.appTop = v.appTop ≫ (isoSections E).hom :=
  (congrArg (fun m : Y' ⟶ Z ↦ m.appTop) h).symm

set_option maxHeartbeats 1500000 in
-- Use the exact original chart maps under the four structural isomorphisms.
/-- The literal affine-chart section pullback follows from its exact
Cartesian scheme model's section pullback. -/
theorem actualAffineConductorChartSectionsPullback_of_model
    (H : IsPullback F.f'.appTop F.g'.appTop F.a'.appTop F.b'.appTop) :
    ActualAffineConductorChartSectionsPullback T a b f g h := by
  exact H.of_iso' (isoSections (baseX T)) (isoSections F.normPullback.isoPullback)
    (isoSections F.origPullback.isoPullback) (isoSections F.condPullback.isoPullback)
    (isoSections_natural _ _ _ _ (fChartIso_over T a b f g F))
    (isoSections_natural _ _ _ _ (gChartIso_over T a b f g F))
    (isoSections_natural _ _ _ _ (aChartIso_over T a b f g F))
    (isoSections_natural _ _ _ _ (bChartIso_over T a b f g h F))

/-- Applying global sections to the exact affine model of a ring
pullback gives the same pullback on the actual global section maps. -/
theorem actualAffineSpecSections_isPullback {Rw Rn Rd Rx : CommRingCat.{0}}
    {p : Rx ⟶ Rn} {q : Rx ⟶ Rd} {u : Rn ⟶ Rw} {v : Rd ⟶ Rw}
    (H : IsPullback p q u v) :
    IsPullback (Spec.map p).appTop (Spec.map q).appTop (Spec.map u).appTop (Spec.map v).appTop :=
  H.of_iso' (Scheme.ΓSpecIso Rx) (Scheme.ΓSpecIso Rn) (Scheme.ΓSpecIso Rd) (Scheme.ΓSpecIso Rw)
    (Scheme.ΓSpecIso_naturality p).symm (Scheme.ΓSpecIso_naturality q).symm
    (Scheme.ΓSpecIso_naturality u).symm (Scheme.ΓSpecIso_naturality v).symm

end WP.AlgebraicGeometry.MarkedCurves
