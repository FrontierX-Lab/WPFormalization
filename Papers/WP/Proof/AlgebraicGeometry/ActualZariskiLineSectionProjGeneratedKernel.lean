import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjGeneratedOpen
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjGlobalEvaluation
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjAffineSubcover
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-! The actual section comparison has trivial scheme-theoretic kernel
on the entire positive generated domain, over arbitrary affine ground. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace HomogeneousLocalization
open WP.AlgebraicGeometry.MarkedCurves

namespace WP.AlgebraicGeometry

variable {X : Scheme.{0}} {ι : Type}
    (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))
    (hu : ∀ i j, IsUnit (u i j))
    (hAff : ∀ i, IsAffineOpen ((⊤ : X.Opens) ⊓ O i))
    (hOverlap : ∀ i j, IsAffineOpen ((⊤ : X.Opens) ⊓ (O i ⊓ O j)))

private abbrev G := actualZariskiLineSectionRing_grade O u
private abbrev W := actualZariskiLineSectionProj_generatedOpen O u
private abbrev f := actualZariskiLineSectionProj_generatedMap O u hu
private abbrev elem {d : ℕ} (s : actualZariskiLinePowerSections O u d) :=
  actualZariskiLineSectionRing_gradeInclusion O u d s

private theorem nonvanishing_le_generatedOpen {d : ℕ} (hd : 0 < d)
    (s : actualZariskiLinePowerSections O u d) :
    actualZariskiLinePowerSections_nonvanishing O u s ≤ W O u := by
  exact iSup_le fun i => le_iSup (fun a :
    (Σ n : ℕ, {_t : actualZariskiLinePowerSections O u n // 0 < n}) × ι =>
      actualZariskiLinePowerSections_chartOpen O u a.1.2.val a.2)
    (⟨⟨d, ⟨s, hd⟩⟩, i⟩)

set_option maxHeartbeats 2800000 in
-- Keep the same transition coefficients in the local and global fractions.
private theorem chartEvaluation {d : ℕ} (hd : 0 < d) (s : actualZariskiLinePowerSections O u d) :
    X.homOfLE (nonvanishing_le_generatedOpen O u hd s) ≫ f O u hu =
      (actualZariskiLinePowerSections_nonvanishing O u s).toSpecΓ ≫
        Spec.map (CommRingCat.ofHom (actualZariskiLineSectionProj_globalEval O u s)) ≫
          Proj.awayι (G O u) (elem O u s) (show elem O u s ∈ G O u d from ⟨s, rfl⟩) hd := by
  apply actualZariskiLineSectionProj_nonvanishing_hom_ext O u s
  intro i
  let V := actualZariskiLinePowerSections_chartOpen O u s i
  let k : V ≤ actualZariskiLinePowerSections_nonvanishing O u s :=
    le_iSup (actualZariskiLinePowerSections_chartOpen O u s) i
  change X.homOfLE k ≫ (X.homOfLE (nonvanishing_le_generatedOpen O u hd s) ≫ f O u hu) = _
  rw [← Category.assoc, Scheme.homOfLE_homOfLE,
    actualZariskiLineSectionProj_generatedMap_chart O u s i hd hu]
  unfold actualZariskiLineSectionProj_chartMap
  rw [← Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_assoc V _ k, ← Spec.map_comp_assoc]
  apply congrArg (fun f => V.toSpecΓ ≫ Spec.map f ≫ Proj.awayι (G O u) (elem O u s)
    (show elem O u s ∈ G O u d from ⟨s, rfl⟩) hd)
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  exact (actualZariskiLineSectionProj_globalEval_chart O u s r i).symm

variable [Finite ι]

include hAff hOverlap

/-- When an original positive nonvanishing open is affine, the literal section
comparison identifies it with its actual standard open in the target Proj. -/
theorem actualZariskiLineSectionProj_generatedMap_isoOn_affineNonvanishing {d : ℕ}
    (hd : 0 < d) (s : actualZariskiLinePowerSections O u d)
    (hV : IsAffineOpen (actualZariskiLinePowerSections_nonvanishing O u s)) :
    let V := actualZariskiLinePowerSections_nonvanishing O u s
    let U := Proj.basicOpen (G O u) (elem O u s)
    ∃ e : V.toScheme ≅ U.toScheme, e.hom ≫ U.ι =
      X.homOfLE (nonvanishing_le_generatedOpen O u hd s) ≫ f O u hu := by
  let V := actualZariskiLinePowerSections_nonvanishing O u s
  let U := Proj.basicOpen (G O u) (elem O u s)
  let E := actualZariskiLineSectionProj_globalEvalIso O u s hAff hOverlap hu
  have hSpecEval : (Scheme.Spec.mapIso E.toCommRingCatIso.op).hom =
      Spec.map (CommRingCat.ofHom (actualZariskiLineSectionProj_globalEval O u s)) := rfl
  let D := Proj.basicOpenIsoSpec (G O u) (elem O u s)
    (show elem O u s ∈ G O u d from ⟨s, rfl⟩) hd
  let _ : IsAffine V.toScheme := hV
  let _ : IsIso V.toSpecΓ := by
    unfold Scheme.Opens.toSpecΓ
    infer_instance
  let _ : IsIso ((Scheme.Spec.mapIso E.toCommRingCatIso.op).hom ≫ D.inv) := inferInstance
  let b : V.toScheme ⟶ U.toScheme :=
    V.toSpecΓ ≫ (Scheme.Spec.mapIso E.toCommRingCatIso.op).hom ≫ D.inv
  let _ : IsIso b := by dsimp only [b]; infer_instance
  refine ⟨asIso b, ?_⟩
  change b ≫ U.ι = _
  simpa only [b, hSpecEval, D, U, Category.assoc, Proj.awayι] using
    (chartEvaluation O u hu hd s).symm

set_option maxRecDepth 4200 in
set_option maxHeartbeats 4400000 in
-- Read sections on the standard affine chart by pulling back to the actual nonvanishing open.
/-- The actual section-generated map identifies the full ring of every
positive standard chart with the functions on its original nonvanishing open. -/
theorem actualZariskiLineSectionProj_generatedMap_basicOpen_app_isIso {d : ℕ}
    (hd : 0 < d) (s : actualZariskiLinePowerSections O u d) :
    IsIso ((f O u hu).app (Proj.basicOpen (G O u) (elem O u s))) := by
  let V := actualZariskiLinePowerSections_nonvanishing O u s
  let U := Proj.basicOpen (G O u) (elem O u s)
  let i := X.homOfLE (nonvanishing_le_generatedOpen O u hd s)
  let E := actualZariskiLineSectionProj_globalEvalIso O u s hAff hOverlap hu
  have hSpecEval : (Scheme.Spec.mapIso E.toCommRingCatIso.op).hom =
      Spec.map (CommRingCat.ofHom (actualZariskiLineSectionProj_globalEval O u s)) := rfl
  let D := Proj.basicOpenIsoSpec (G O u) (elem O u s)
    (show elem O u s ∈ G O u d from ⟨s, rfl⟩) hd
  let b : V.toScheme ⟶ U.toScheme :=
    V.toSpecΓ ≫ (Scheme.Spec.mapIso E.toCommRingCatIso.op).hom ≫ D.inv
  have hb : i ≫ f O u hu = b ≫ U.ι := by
    simpa only [i, b, hSpecEval, D, U, Category.assoc, Proj.awayι] using
      chartEvaluation O u hu hd s
  let _ : IsIso V.toSpecΓ.appTop := by
    rw [Scheme.Opens.toSpecΓ_appTop]
    infer_instance
  let _ : IsIso b.appTop := by
    unfold b
    simp only [Scheme.Hom.comp_appTop]
    infer_instance
  have hbTop : IsIso ((b ≫ U.ι).appLE U ⊤ (by simp)) := by
    rw [← Scheme.Hom.appLE_comp_appLE b U.ι U ⊤ ⊤ U.ι_preimage_self.ge le_top]
    have e : b.appLE ⊤ ⊤ le_top = b.appTop := b.appLE_eq_app
    rw [e]
    infer_instance
  have hTop : (⊤ : V.toScheme.Opens) ≤ (i ≫ f O u hu) ⁻¹ᵁ U := by rw [hb]; simp
  let hPre : (⊤ : V.toScheme.Opens) ≤ i ⁻¹ᵁ ((f O u hu) ⁻¹ᵁ U) := hTop
  have hTransport (g : V.toScheme ⟶ Proj (G O u)) (e : ⊤ ≤ g ⁻¹ᵁ U)
      (h : g = b ≫ U.ι) : IsIso (g.appLE U ⊤ e) := by
    subst g
    exact hbTop
  have hApp := hTransport _ hTop hb
  rw [Scheme.Hom.comp_appLE] at hApp
  have hImage : i ''ᵁ (⊤ : V.toScheme.Opens) = (f O u hu) ⁻¹ᵁ U := by
    unfold i
    rw [Scheme.Hom.image_top_eq_opensRange, Scheme.opensRange_homOfLE]
    exact (actualZariskiLineSectionProj_generatedMap_preimage O u s hd hu).symm
  have hRestriction {T : (W O u).toScheme.Opens} (e : i ''ᵁ (⊤ : V.toScheme.Opens) = T)
      (k : ⊤ ≤ i ⁻¹ᵁ T) : IsIso (i.appLE T ⊤ k) := by
    subst T
    rw [← i.appIso_hom' ⊤]
    infer_instance
  let _ := hRestriction hImage hPre
  let _ := hApp
  exact IsIso.of_isIso_comp_right ((f O u hu).app U) (i.appLE ((f O u hu) ⁻¹ᵁ U) ⊤ hPre)

/-- The actual section-generated map detects every function on an
original positive standard chart, including nilpotent coefficients. -/
theorem actualZariskiLineSectionProj_generatedMap_basicOpen_app_injective {d : ℕ}
    (hd : 0 < d) (s : actualZariskiLinePowerSections O u d) :
    Function.Injective ((f O u hu).app (Proj.basicOpen (G O u) (elem O u s))) := by
  let _ := actualZariskiLineSectionProj_generatedMap_basicOpen_app_isIso O u hu hAff hOverlap hd s
  exact (ConcreteCategory.bijective_of_isIso _).injective

set_option maxHeartbeats 3000000 in
-- Compare the full sheaf morphism on the basis of positive standard affine opens.
/-- The literal section comparison identifies the target structure sheaf on every open
with the pushforward from its original generated domain. -/
theorem actualZariskiLineSectionProj_generatedMap_app_isIso (V : (Proj (G O u)).Opens) :
    IsIso ((f O u hu).app V) := by
  let B := Σ d : ℕ, {s : actualZariskiLinePowerSections O u d // 0 < d}
  let U (j : B) : (Proj (G O u)).Opens := Proj.basicOpen (G O u) (elem O u j.2.val)
  have hB : Opens.IsBasis (Set.range U) := by
    rw [Opens.isBasis_iff_nbhd]
    intro D x hx
    obtain ⟨d, hd, s, hs, hD⟩ := actualZariskiLineSectionProj_positive_basis O u hx
    exact ⟨U ⟨d, ⟨s, hd⟩⟩, ⟨_, rfl⟩, hs, hD⟩
  let c := f O u hu
  let φ : (Proj (G O u)).sheaf ⟶
      (TopCat.Sheaf.pushforward CommRingCat c.base).obj (W O u).toScheme.sheaf := ⟨c.c⟩
  let _ : IsIso φ := TopCat.Sheaf.isIso_iff_isIso_basis hB (fun j =>
    actualZariskiLineSectionProj_generatedMap_basicOpen_app_isIso O u hu hAff hOverlap
      j.2.property j.2.val)
  let _ : IsIso c.c := inferInstanceAs (IsIso ((TopCat.Sheaf.forget CommRingCat _).map φ))
  exact inferInstanceAs (IsIso (c.c.app (op V)))

set_option maxHeartbeats 3000000 in
-- Detect the kernel ideal on the original positive affine cover.
/-- The actual generated comparison has zero ideal kernel even when the
affine base and the original curve have nilpotents. -/
theorem actualZariskiLineSectionProj_generatedMap_isSchemeTheoreticallyDominant
    [QuasiCompact (f O u hu)] : IsSchemeTheoreticallyDominant (f O u hu) := by
  rw [isSchemeTheoreticallyDominant_iff]
  let I := Σ d : ℕ, {s : actualZariskiLinePowerSections O u d // 0 < d}
  let U (i : I) : (Proj (G O u)).affineOpens := ⟨Proj.basicOpen (G O u) (elem O u i.2.val),
    Proj.isAffineOpen_basicOpen (G O u) _
      (show elem O u i.2.val ∈ G O u i.1 from ⟨i.2.val, rfl⟩) i.2.property⟩
  have hU : (⨆ i : I, (U i).val) = ⊤ := by
    apply eq_top_iff.mpr
    intro z _
    obtain ⟨d, hd, s, hs, _⟩ := actualZariskiLineSectionProj_positive_basis O u
      (V := ⊤) (Opens.mem_top z)
    exact Opens.mem_iSup.mpr ⟨⟨d, ⟨s, hd⟩⟩, hs⟩
  apply Scheme.IdealSheafData.ext_of_iSup_eq_top U hU
  intro i
  rw [Scheme.Hom.ker_apply, Scheme.IdealSheafData.ideal_bot]
  exact (RingHom.injective_iff_ker_eq_bot _).mp
    (actualZariskiLineSectionProj_generatedMap_basicOpen_app_injective O u hu hAff hOverlap
      i.2.property i.2.val)

variable {R : Type} [CommRing R] (p : X ⟶ Spec (CommRingCat.of R))

/-- The scheme-theoretic image of the affine-ground original comparison
is its full original section Proj when the generated comparison is quasicompact. -/
theorem actualAffineSectionProj_generatedImage_isIso
    [QuasiCompact (f O u hu)] : IsIso (actualAffineSectionProj_generatedMap O u p hu).imageι := by
  let E := actualAffineSectionRing_groundProjIso p O u
  let _ : IsSchemeTheoreticallyDominant (f O u hu) :=
    actualZariskiLineSectionProj_generatedMap_isSchemeTheoreticallyDominant O u hu hAff hOverlap
  let a := actualAffineSectionProj_generatedMap O u p hu
  let _ : IsSchemeTheoreticallyDominant a :=
    inferInstanceAs (IsSchemeTheoreticallyDominant (f O u hu ≫ E.inv))
  change IsIso a.ker.subschemeι
  exact (Scheme.isIso_subschemeι_iff_eq_bot _).mpr a.ker_eq_bot

end WP.AlgebraicGeometry
