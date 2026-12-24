import Papers.WP.Proof.AlgebraicGeometry.ActualCartierIdealFrameBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualReducedCurveComponentNormalizationCoproduct
import Papers.WP.Proof.Geometry.OriginalExtAmbientTwist
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-! A map of original line modules on a reduced curve is determined
by its genuine inverse image on the finite original normalization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Gluing
open WP.Geometry.ModuleHomSheaf.UnitPullback WP.Geometry.ModuleHomSheaf.LineFrame

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem unitCoefficient_injective {X : Scheme.{0}} :
    Function.Injective (unitCoefficient (C := X)) := by
  intro a b h
  ext U r
  rw [unitMapValue, unitMapValue, h]

private theorem pullbackMap_unit_injective {X Y : Scheme.{0}}
    (f : Y ⟶ X) [IsSchemeTheoreticallyDominant f] [QuasiCompact f] :
    Function.Injective (fun a : unit X ⟶ unit X ↦ (Scheme.Modules.pullback f).map a) := by
  intro a b hab
  have h := congrArg (fun c ↦ unitCoefficient ((unitPullbackIso f).inv ≫ c ≫
    (unitPullbackIso f).hom)) hab
  rw [unitCoefficient_pullback, unitCoefficient_pullback] at h
  exact unitCoefficient_injective (f.app_injective ⊤ h)

private theorem moduleMaps_eq_of_openPullbacks {X : Scheme.{0}} {M N : X.Modules}
    {s t : M ⟶ N} {ι : Type} (U : ι → X.Opens) (hU : iSup U = ⊤)
    (hPull : ∀ i, (Scheme.Modules.pullback (U i).ι).map s =
      (Scheme.Modules.pullback (U i).ι).map t) : s = t := by
  have hRestrict (i : ι) : (Scheme.Modules.restrictFunctor (U i).ι).map s =
      (Scheme.Modules.restrictFunctor (U i).ι).map t := by
    let E := Scheme.Modules.restrictFunctorIsoPullback (U i).ι
    apply (cancel_mono (E.hom.app N)).mp
    rw [E.hom.naturality, E.hom.naturality]
    exact congrArg (E.hom.app M ≫ ·) (hPull i)
  apply (globalHomEquiv X M N).symm.injective
  change s.over ⊤ = t.over ⊤
  let H : TopCat.Sheaf AddCommGrpCat X :=
    ⟨(homSheaf X M N).presheaf, (homSheaf X M N).isSheaf⟩
  apply H.eq_of_locally_eq' U ⊤ (fun _ ↦ homOfLE le_top)
  · rw [hU]
  · intro i
    change restrict X M N le_top (s.over ⊤) = restrict X M N le_top (t.over ⊤)
    rw [restrict_over, restrict_over]
    apply (homSectionSchemeEquiv X M N (U i)).injective
    rw [homSectionSchemeEquiv_over, homSectionSchemeEquiv_over]
    exact hRestrict i

set_option maxHeartbeats 1700000 in
-- Compare the actual pulled morphisms in the two unit frames on each original open.
/-- A quasi-compact schematically dominant morphism detects the original
maps between two modules with genuine common local line frames. -/
theorem actualSchematicallyDominant_detects_framedModuleMaps
    {X Y : Scheme.{0}} (f : Y ⟶ X) [IsSchemeTheoreticallyDominant f] [QuasiCompact f]
    (M N : X.Modules) {ι : Type} (U : ι → X.Opens) (hU : iSup U = ⊤)
    (a : ∀ i, unit (U i).toScheme ≅ (Scheme.Modules.pullback (U i).ι).obj M)
    (b : ∀ i, unit (U i).toScheme ≅ (Scheme.Modules.pullback (U i).ι).obj N) :
    Function.Injective (fun t : M ⟶ N ↦ (Scheme.Modules.pullback f).map t) := by
  intro s t hst
  have hPull (i : ι) : (Scheme.Modules.pullback (U i).ι).map s =
      (Scheme.Modules.pullback (U i).ι).map t := by
    let j := (U i).ι
    let v := pullback.fst f j
    let g := pullback.snd f j
    let _ : QuasiCompact g := inferInstanceAs (QuasiCompact (pullback.snd f j))
    let _ : IsSchemeTheoreticallyDominant g :=
      inferInstanceAs (IsSchemeTheoreticallyDominant (pullback.snd f j))
    let P := Scheme.Modules.pullback j
    let G := Scheme.Modules.pullback g
    let V := Scheme.Modules.pullback v
    let F := Scheme.Modules.pullback f
    let E : P ⋙ G ≅ F ⋙ V :=
      Scheme.Modules.pullbackComp g j ≪≫ Scheme.Modules.pullbackCongr pullback.condition.symm ≪≫
        (Scheme.Modules.pullbackComp v f).symm
    have hG : G.map (P.map s) = G.map (P.map t) := by
      apply (cancel_mono (E.hom.app N)).mp
      change (P ⋙ G).map s ≫ E.hom.app N = (P ⋙ G).map t ≫ E.hom.app N
      rw [E.hom.naturality, E.hom.naturality]
      change _ ≫ V.map (F.map s) = _ ≫ V.map (F.map t)
      exact congrArg (fun z ↦ E.hom.app M ≫ V.map z) (show F.map s = F.map t from hst)
    let α := a i
    let β := b i
    have hAB : α.hom ≫ P.map s ≫ β.inv = α.hom ≫ P.map t ≫ β.inv :=
      pullbackMap_unit_injective g (by
        change G.map (α.hom ≫ P.map s ≫ β.inv) = G.map (α.hom ≫ P.map t ≫ β.inv)
        simp only [Functor.map_comp, hG])
    exact (cancel_epi α.hom).mp ((cancel_mono β.inv).mp (by
      simpa only [Category.assoc] using hAB))
  exact moduleMaps_eq_of_openPullbacks U hU hPull

/-- A finite surjective morphism onto a reduced scheme detects the
original maps between two modules with genuine common local line frames. -/
theorem actualFiniteSurjective_detects_framedModuleMaps
    {X Y : Scheme.{0}} [IsReduced X] (f : Y ⟶ X) [IsFinite f] [Surjective f]
    (M N : X.Modules) {ι : Type} (U : ι → X.Opens) (hU : iSup U = ⊤)
    (a : ∀ i, unit (U i).toScheme ≅ (Scheme.Modules.pullback (U i).ι).obj M)
    (b : ∀ i, unit (U i).toScheme ≅ (Scheme.Modules.pullback (U i).ι).obj N) :
    Function.Injective (fun t : M ⟶ N ↦ (Scheme.Modules.pullback f).map t) := by
  let _ : IsSchemeTheoreticallyDominant f := IsSchemeTheoreticallyDominant.of_isDominant f
  exact actualSchematicallyDominant_detects_framedModuleMaps f M N U hU a b

/-- Maps of original line modules on a reduced scheme are determined
by their restrictions to an actual dense quasi-compact open. -/
theorem actualDenseOpen_detects_framedModuleMaps
    {X : Scheme.{0}} [IsReduced X] (V : X.Opens) [QuasiCompact V.ι]
    (hDense : Dense (V : Set X))
    (M N : X.Modules) {ι : Type} (U : ι → X.Opens) (hU : iSup U = ⊤)
    (a : ∀ i, unit (U i).toScheme ≅ (Scheme.Modules.pullback (U i).ι).obj M)
    (b : ∀ i, unit (U i).toScheme ≅ (Scheme.Modules.pullback (U i).ι).obj N) :
    Function.Injective (fun t : M ⟶ N ↦ (Scheme.Modules.pullback V.ι).map t) := by
  let _ : IsDominant V.ι := ⟨by change Dense (Set.range V.ι); rwa [Scheme.Opens.range_ι]⟩
  let _ : IsSchemeTheoreticallyDominant V.ι := IsSchemeTheoreticallyDominant.of_isDominant V.ι
  exact actualSchematicallyDominant_detects_framedModuleMaps V.ι M N U hU a b

/-- The original finite normalized component coproduct detects maps of
the genuine locally framed lines on the original reduced curve. -/
theorem actualCurveNormalization_detects_framedModuleMaps
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [IsReduced X]
    (q : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType q]
    {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X)
    (M N : X.Modules) {ι : Type} (U : ι → X.Opens) (hU : iSup U = ⊤)
    (a : ∀ i, unit (U i).toScheme ≅ (Scheme.Modules.pullback (U i).ι).obj M)
    (b : ∀ i, unit (U i).toScheme ≅ (Scheme.Modules.pullback (U i).ι).obj N) :
    Function.Injective (fun t : M ⟶ N ↦
      (Scheme.Modules.pullback (actualReducedCurveComponentNormalizationMap e)).map t) := by
  let f := actualReducedCurveComponentNormalizationMap e
  let _ : IsFinite f := actualReducedCurveComponentNormalizationMap_finite e q
  let _ : Surjective f := actualReducedCurveComponentNormalizationMap_surjective e q
  exact actualFiniteSurjective_detects_framedModuleMaps f M N U hU a b

set_option maxHeartbeats 1800000 in
-- Pass through the actual open immersion of each original normalization summand.
/-- On the true normalized coproduct, the genuine componentwise
pullbacks jointly detect module morphisms. -/
theorem actualNormalizedCoproduct_detects_componentMaps
    {X : Scheme.{0}} {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X)
    {M N : (actualReducedCurveComponentNormalization e).Modules} {s t : M ⟶ N}
    (h : ∀ j, (Scheme.Modules.pullback (Sigma.ι (fun j ↦ actualIntegralSchemeNormalization
      (actualReducedCurveComponent (e j))) j)).map s =
      (Scheme.Modules.pullback (Sigma.ι (fun j ↦ actualIntegralSchemeNormalization
        (actualReducedCurveComponent (e j))) j)).map t) :
    s = t := by
  let C := fun j ↦ actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))
  let W (j : Fin (n + 1)) := (Sigma.ι C j).opensRange
  have hCover : iSup W = ⊤ := (sigmaOpenCover C).iSup_opensRange
  apply moduleMaps_eq_of_openPullbacks W hCover
  intro j
  let v := (Sigma.ι C j).isoOpensRange
  have hv : v.inv ≫ Sigma.ι C j = (W j).ι := by
    apply (cancel_epi v.hom).mp
    rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    exact (Sigma.ι C j).isoOpensRange_hom_ι.symm
  let E := Scheme.Modules.pullbackComp v.inv (Sigma.ι C j) ≪≫ Scheme.Modules.pullbackCongr hv
  apply (cancel_epi (E.hom.app M)).mp
  rw [← E.hom.naturality, ← E.hom.naturality]
  change (Scheme.Modules.pullback v.inv).map ((Scheme.Modules.pullback (Sigma.ι C j)).map s) ≫ _ =
    (Scheme.Modules.pullback v.inv).map ((Scheme.Modules.pullback (Sigma.ι C j)).map t) ≫ _
  exact congrArg (fun a ↦ (Scheme.Modules.pullback v.inv).map a ≫ E.hom.app N) (h j)

/-- Two genuine original line module maps agree as soon as their
pullbacks agree on every actual normalized component. -/
theorem actualCurveNormalizedComponents_detect_framedMaps
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [IsReduced X]
    (q : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType q]
    {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X)
    (M N : X.Modules) {ι : Type} (U : ι → X.Opens) (hU : iSup U = ⊤)
    (a : ∀ i, unit (U i).toScheme ≅ (Scheme.Modules.pullback (U i).ι).obj M)
    (b : ∀ i, unit (U i).toScheme ≅ (Scheme.Modules.pullback (U i).ι).obj N)
    {s t : M ⟶ N}
    (h : ∀ j, (Scheme.Modules.pullback (actualIntegralSchemeNormalizationMap
      (actualReducedCurveComponent (e j)) ≫ actualReducedCurveComponentι (e j))).map s =
      (Scheme.Modules.pullback (actualIntegralSchemeNormalizationMap
        (actualReducedCurveComponent (e j)) ≫ actualReducedCurveComponentι (e j))).map t) :
    s = t := by
  apply actualCurveNormalization_detects_framedModuleMaps q e M N U hU a b
  apply actualNormalizedCoproduct_detects_componentMaps e
  intro j
  let C := fun j ↦ actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))
  let i := Sigma.ι C j
  let f := actualReducedCurveComponentNormalizationMap e
  have hi : i ≫ f = actualIntegralSchemeNormalizationMap
      (actualReducedCurveComponent (e j)) ≫ actualReducedCurveComponentι (e j) :=
    Sigma.ι_comp_desc _ _
  let E := Scheme.Modules.pullbackComp i f ≪≫ Scheme.Modules.pullbackCongr hi
  apply (cancel_mono (E.hom.app N)).mp
  change ((Scheme.Modules.pullback f) ⋙ (Scheme.Modules.pullback i)).map s ≫ E.hom.app N =
    ((Scheme.Modules.pullback f) ⋙ (Scheme.Modules.pullback i)).map t ≫ E.hom.app N
  rw [E.hom.naturality, E.hom.naturality]
  exact congrArg (E.hom.app M ≫ ·) (h j)

/-- The original global Hom sections vanish when the genuine Hom
sections vanish on every original normalized component. -/
theorem actualCurveNormalizedComponents_globalHomSections_subsingleton
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [IsReduced X]
    (q : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType q]
    {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X)
    (M N : X.Modules) {ι : Type} (U : ι → X.Opens) (hU : iSup U = ⊤)
    (a : ∀ i, unit (U i).toScheme ≅ (Scheme.Modules.pullback (U i).ι).obj M)
    (b : ∀ i, unit (U i).toScheme ≅ (Scheme.Modules.pullback (U i).ι).obj N)
    (h : ∀ j, let f := actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j)) ≫
        actualReducedCurveComponentι (e j)
      Subsingleton ((Scheme.Modules.pullback f).obj M ⟶ (Scheme.Modules.pullback f).obj N)) :
    Subsingleton (HomSection X M N ⊤) := by
  let _ : Subsingleton (M ⟶ N) :=
    ⟨fun _ _ ↦ actualCurveNormalizedComponents_detect_framedMaps q e M N U hU a b
      (fun j ↦ (h j).elim _ _)⟩
  exact (globalHomEquiv X M N).injective.subsingleton

end WP.AlgebraicGeometry.MarkedCurves
