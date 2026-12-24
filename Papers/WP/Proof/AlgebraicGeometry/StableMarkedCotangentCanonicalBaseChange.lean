import Papers.WP.Proof.AlgebraicGeometry.StableMarkedCotangentLocalLine
import Papers.WP.Proof.AlgebraicGeometry.AffineMarkedCanonicalBaseChange

/-! The original intrinsic cotangent comparison commutes with every base change. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct TopologicalSpace
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.SectionConormal.BaseChange

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S T : Scheme.{0}} {g n : ℕ}

/-- The actual ideal of one original marked section has its canonical
comparison to the ideal of the Cartesian section. -/
abbrev stableMarkedIdeal_baseChangeMap
    (F : StableMarkedCurveFamily S g n) (f : T ⟶ S) (k : Fin n) :=
  beta (F.prestable.marks k) ((cartesianStableFamily F f).prestable.marks k)
    (pullback.fst F.prestable.projection f) f
    (cartesianMarks_fst F.prestable.projection f F.prestable.marks F.prestable.section_eq k)

set_option maxHeartbeats 800000 in
-- The section chart retains both actual scheme projections and the intrinsic ideal inclusion.

/-- The Cartesian extension of the original section chart carries the
actual section and the invertible ideal comparison over the whole chart. -/
theorem stableMarkedIdeal_baseChange_chart_exists
    (F : StableMarkedCurveFamily S g n) (k : Fin n) (f : T ⟶ S)
    {x : S} (C : StableMarkedAffineSectionChart F k x)
    {R' : Type} [CommRing R'] (v : Spec (CommRingCat.of R') ⟶ T) [IsOpenImmersion v]
    (r : Γ(S, C.baseOpen) ⟶ CommRingCat.of R')
    (hr : v ≫ f = Spec.map r ≫ C.baseAffine.fromSpec) :
    ∃ (Z : Scheme.{0}) (a : Z ⟶ (cartesianStableFamily F f).prestable.curve)
      (m : Spec (CommRingCat.of R') ⟶ Z),
      IsOpenImmersion a ∧ m ≫ a = v ≫ (cartesianStableFamily F f).prestable.marks k ∧
        IsIso ((Scheme.Modules.pullback a).map (stableMarkedIdeal_baseChangeMap F f k)) := by
  let R := Γ(S, C.baseOpen)
  let A := C.ring
  let : Algebra R A := C.ground.hom.toAlgebra
  let : Algebra R R' := r.hom.toAlgebra
  let ε₀ : A →ₐ[R] R :=
    { __ := C.sectionRing.hom
      commutes' a := congrArg (fun m : R ⟶ R => m a) C.sectionRing_ground }
  let B := R' ⊗[R] A
  let ε := baseChangedAugmentation (T := R') ε₀
  let b : Spec (CommRingCat.of B) ⟶ Spec A :=
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : A →ₐ[R] B).toRingHom)
  let q : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of R') :=
    Spec.map (CommRingCat.ofHom (algebraMap R' B))
  let u := Spec.map r
  let w := C.baseAffine.fromSpec
  let l := C.intoCurve
  have hl : IsOpenImmersion l := C.open_intoCurve
  let p := F.prestable.projection
  let σ := F.prestable.marks k
  let ε₀s := Spec.map (CommRingCat.ofHom ε₀.toRingHom)
  let εs := Spec.map (CommRingCat.ofHom ε.toRingHom)
  have h₀ : ε₀s ≫ l = w ≫ σ := C.intoCurve_mark
  have h₁ : εs ≫ b = u ≫ ε₀s := affineSection_tensorSquare_comm (T := R') ε₀
  have hq : εs ≫ q = 𝟙 _ := by
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    exact ε.commutes z
  have hchart : IsPullback b q (l ≫ p) (v ≫ f) := by
    rw [C.intoCurve_ground, hr]
    have h : IsPullback b q (Spec.map C.ground) u :=
      (isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct R R' A)).flip
    exact isPullback_comp_mono h w
  let a₀ : Spec (CommRingCat.of B) ⟶ pullback p (v ≫ f) :=
    pullback.lift (b ≫ l) q (by rw [Category.assoc]; exact hchart.w)
  have ha₀₁ : a₀ ≫ pullback.fst p (v ≫ f) = b ≫ l := pullback.lift_fst _ _ _
  have ha₀₂ : a₀ ≫ pullback.snd p (v ≫ f) = q := pullback.lift_snd _ _ _
  have ha₀ : IsOpenImmersion a₀ := by
    have h := IsPullback.of_bot (ha₀₂.symm ▸ hchart) ha₀₁.symm
      (IsPullback.of_hasPullback p (v ≫ f))
    exact MorphismProperty.of_isPullback (P := @IsOpenImmersion) h C.open_intoCurve
  let G := cartesianStableFamily F f
  let τ := G.prestable.marks k
  let hF : G.prestable.curve ⟶ F.prestable.curve := pullback.fst p f
  let e := WP.Geometry.Prestable.iteratedPullbackIso p f v
  let a : Spec (CommRingCat.of B) ⟶ G.prestable.curve :=
    a₀ ≫ e.inv ≫ pullback.fst (pullback.snd p f) v
  have ha : IsOpenImmersion a := by dsimp only [a]; infer_instance
  have heF : e.inv ≫ pullback.fst (pullback.snd p f) v ≫ pullback.fst p f =
      pullback.fst p (v ≫ f) := by
    rw [← WP.Geometry.Prestable.iteratedPullbackIso_fst p f v]
    exact e.inv_hom_id_assoc _
  have htotal : a ≫ hF = b ≫ l := by
    rw [show a ≫ hF = a₀ ≫ e.inv ≫ pullback.fst (pullback.snd p f) v ≫ pullback.fst p f by
      simp only [a, hF, Category.assoc], heF, ha₀₁]
  have heG : e.inv ≫ pullback.fst (pullback.snd p f) v ≫ pullback.snd p f =
      pullback.snd p (v ≫ f) ≫ v := by
    rw [pullback.condition, ← Category.assoc, ← WP.Geometry.Prestable.iteratedPullbackIso_snd p f v]
    rw [e.inv_hom_id_assoc]
  have hground : a ≫ G.prestable.projection = q ≫ v := by
    change (a₀ ≫ e.inv ≫ pullback.fst (pullback.snd p f) v) ≫ pullback.snd p f = _
    calc
      _ = a₀ ≫ (e.inv ≫ pullback.fst (pullback.snd p f) v ≫ pullback.snd p f) := by
        simp only [Category.assoc]
      _ = a₀ ≫ (pullback.snd p (v ≫ f) ≫ v) := congrArg (a₀ ≫ ·) heG
      _ = q ≫ v := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ v) ha₀₂)
  have h₂ : τ ≫ hF = f ≫ σ :=
    cartesianMarks_fst p f F.prestable.marks F.prestable.section_eq k
  have h₃ : εs ≫ a = v ≫ τ := by
    apply pullback.hom_ext
    · change (εs ≫ a) ≫ hF = (v ≫ τ) ≫ hF
      calc
        _ = εs ≫ (b ≫ l) := (Category.assoc _ _ _).trans (congrArg (εs ≫ ·) htotal)
        _ = (u ≫ ε₀s) ≫ l := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ l) h₁)
        _ = u ≫ (w ≫ σ) := (Category.assoc _ _ _).trans (congrArg (u ≫ ·) h₀)
        _ = (v ≫ f) ≫ σ := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ σ) hr.symm)
        _ = (v ≫ τ) ≫ hF := (Category.assoc _ _ _).trans
          ((congrArg (v ≫ ·) h₂.symm).trans (Category.assoc _ _ _).symm)
    · change (εs ≫ a) ≫ G.prestable.projection = (v ≫ τ) ≫ G.prestable.projection
      calc
        _ = εs ≫ (q ≫ v) := (Category.assoc _ _ _).trans (congrArg (εs ≫ ·) hground)
        _ = v := (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ v) hq).trans (Category.id_comp _))
        _ = _ := ((Category.assoc v τ _).trans
          ((congrArg (v ≫ ·) (G.prestable.section_eq k)).trans (Category.comp_id v))).symm
  have hσ : σ ≫ p = 𝟙 _ := F.prestable.section_eq k
  have hq₀ : ε₀s ≫ Spec.map C.ground = 𝟙 _ := by
    change Spec.map C.sectionRing ≫ Spec.map C.ground = 𝟙 _
    rw [← Spec.map_comp, C.sectionRing_ground, Spec.map_id R]
  have h₀cart : IsPullback ε₀s w l σ :=
    sectionChart_isPullback p σ hσ (Spec.map C.ground) ε₀s hq₀ w l C.intoCurve_ground h₀
  have h₃cart : IsPullback εs v a τ :=
    sectionChart_isPullback G.prestable.projection τ (G.prestable.section_eq k)
      q εs hq v a hground h₃
  have hcσ : IsClosedImmersion σ := stableMarked_section_isClosedImmersion F k
  have hcτ : IsClosedImmersion τ := stableMarked_section_isClosedImmersion G k
  have hc₀ : IsClosedImmersion ε₀s :=
    IsClosedImmersion.spec_of_surjective _ (fun z => ⟨algebraMap R A z, ε₀.commutes z⟩)
  have hc : IsClosedImmersion εs :=
    IsClosedImmersion.spec_of_surjective _ (fun z => ⟨algebraMap R' B z, ε.commutes z⟩)
  have hOld : IsIso (beta σ ε₀s l w h₀) := openBeta_isIso σ ε₀s l w h₀ h₀cart
  have hAffine : IsIso (beta ε₀s εs b u h₁) := affineSection_tensorBeta_isIso (T := R') ε₀
  have hNew : IsIso (beta τ εs a v h₃) := openBeta_isIso τ εs a v h₃ h₃cart
  have hcomp₀ : IsIso (beta σ εs (b ≫ l) (u ≫ w)
      (compositeSquare σ ε₀s εs l w h₀ b u h₁)) := by
    rw [← beta_comp σ ε₀s εs l w h₀ b u h₁]
    infer_instance
  have hcomp₁ : IsIso (beta σ εs (a ≫ hF) (v ≫ f)
      (compositeSquare σ τ εs hF f h₂ a v h₃)) :=
    (beta_isIso_congr σ εs htotal.symm hr.symm _ _).mp hcomp₀
  let β := beta σ τ hF f h₂
  have hcomp : IsIso ((Scheme.Modules.pullbackComp a hF).inv.app (ideal σ) ≫
      (Scheme.Modules.pullback a).map β ≫ beta τ εs a v h₃) := by
    rw [beta_comp σ τ εs hF f h₂ a v h₃]
    exact hcomp₁
  have hs : IsIso ((Scheme.Modules.pullback a).map β ≫ beta τ εs a v h₃) :=
    IsIso.of_isIso_comp_left ((Scheme.Modules.pullbackComp a hF).inv.app (ideal σ)) _
  have hb : IsIso ((Scheme.Modules.pullback a).map β) :=
    IsIso.of_isIso_comp_right _ (beta τ εs a v h₃)
  exact ⟨_,a,εs,ha,h₃,hb⟩

/-- The original cotangent comparison restricts to the genuine marked
affine charts, as the pullback of the calculated ideal comparison. -/
private theorem stableMarkedCotangent_chartMap_isIso
    (F : StableMarkedCurveFamily S g n) (k : Fin n) (f : T ⟶ S)
    {x : S} (C : StableMarkedAffineSectionChart F k x)
    {R' : Type} [CommRing R'] (v : Spec (CommRingCat.of R') ⟶ T) [IsOpenImmersion v]
    (r : Γ(S, C.baseOpen) ⟶ CommRingCat.of R')
    (hr : v ≫ f = Spec.map r ≫ C.baseAffine.fromSpec) :
    IsIso ((Scheme.Modules.pullback v).map (stableMarkedCotangent_baseChangeMap F f k)) := by
  obtain ⟨Z,a,m,_,hm,hβ⟩ := stableMarkedIdeal_baseChange_chart_exists F k f C v r hr
  let τ := (cartesianStableFamily F f).prestable.marks k
  let β := stableMarkedIdeal_baseChangeMap F f k
  have hlast := isIso_iterated_pullback_of_comp_eq v τ m a hm.symm β
  change IsIso ((Scheme.Modules.pullback v).map ((Scheme.Modules.pullback τ).map β)) at hlast
  unfold stableMarkedCotangent_baseChangeMap conormalMap
  simp only [Functor.map_comp]
  infer_instance

set_option maxHeartbeats 800000 in
-- The argument compares the intrinsic pullback on the original affine cover.
/-- The original marked cotangent comparison is invertible along an arbitrary
map of bases, with no flatness restriction. -/
theorem stableMarkedCotangent_baseChangeMap_isIso
    (F : StableMarkedCurveFamily S g n) (f : T ⟶ S) (k : Fin n) :
    IsIso (stableMarkedCotangent_baseChangeMap F f k) := by
  classical
  have hchart (t : T) : Nonempty (StableMarkedAffineSectionChart F k (f t)) :=
    stableMarkedAffineSectionChart_exists F k (f t)
  let C (t : T) := (hchart t).some
  have hexists (t : T) : ∃ (V : T.Opens) (_ : IsAffineOpen V),
      t ∈ V ∧ V ≤ f ⁻¹ᵁ (C t).baseOpen := by
    have ht : t ∈ f ⁻¹ᵁ (C t).baseOpen := (C t).point_mem
    obtain ⟨_, ⟨V, hV, rfl⟩, hv, hle⟩ :=
      T.isBasis_affineOpens.exists_subset_of_mem_open ht (f ⁻¹ᵁ (C t).baseOpen).2
    exact ⟨V, hV, hv, hle⟩
  choose V hV htV hsub using hexists
  have hcover : iSup V = ⊤ := by
    apply top_unique
    intro t _
    exact Opens.mem_iSup.mpr ⟨t, htV t⟩
  apply isIso_of_scheme_restrictions (stableMarkedCotangent_baseChangeMap F f k) V hcover
  intro t
  let v := (hV t).fromSpec
  let r := f.appLE (C t).baseOpen (V t) (hsub t)
  have hr : v ≫ f = Spec.map r ≫ (C t).baseAffine.fromSpec :=
    (IsAffineOpen.SpecMap_appLE_fromSpec f (C t).baseAffine (hV t) (hsub t)).symm
  have hi := stableMarkedCotangent_chartMap_isIso F k f (C t) v r hr
  let e := (hV t).isoSpec
  have he : e.hom ≫ v = (V t).ι := (hV t).isoSpec_hom_fromSpec
  have hj : IsIso ((Scheme.Modules.pullback e.hom).map
      ((Scheme.Modules.pullback v).map (stableMarkedCotangent_baseChangeMap F f k))) :=
    inferInstance
  have hι := (NatIso.isIso_map_iff
    (Scheme.Modules.pullbackComp e.hom v ≪≫ Scheme.Modules.pullbackCongr he)
    (stableMarkedCotangent_baseChangeMap F f k)).mp hj
  exact (NatIso.isIso_map_iff (Scheme.Modules.restrictFunctorIsoPullback (V t).ι)
    (stableMarkedCotangent_baseChangeMap F f k)).mpr hι

end WP.AlgebraicGeometry.MarkedCurves
