import Papers.WP.Proof.Geometry.ActualChangedSectionPolynomialCharts
import Mathlib.CategoryTheory.Sites.LocalProperties

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped WP.Geometry.ThreePatchBase
namespace WP.Geometry.SectionConormal.BaseChange

/-- Postcomposing both legs by a mono preserves the actual Cartesian square. -/
theorem isPullback_comp_mono {D : Type*} [Category* D] {P X Y Z W : D}
    {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback a b f g) (m : Z ⟶ W) [Mono m] : IsPullback a b (f ≫ m) (g ≫ m) := by
  refine IsPullback.of_isLimit' ⟨by
    simpa only [Category.assoc] using congrArg (fun x => x ≫ m) h.w⟩ ?_
  refine PullbackCone.IsLimit.mk _
    (fun c => h.lift c.fst c.snd ((cancel_mono m).mp (by simpa using c.condition))) ?_ ?_ ?_
  · intro c
    exact h.lift_fst _ _ _
  · intro c
    exact h.lift_snd _ _ _
  · intro c k h₁ h₂
    exact h.hom_ext (by rw [h₁, h.lift_fst]) (by rw [h₂, h.lift_snd])

/-- A commuting smooth section chart with its ground map is genuinely Cartesian on the section. -/
theorem sectionChart_isPullback {B C A D : Scheme.{0}}
    (p : C ⟶ B) (s : B ⟶ C) (ps : s ≫ p = 𝟙 B)
    (q : D ⟶ A) (t : A ⟶ D) (tq : t ≫ q = 𝟙 A)
    (v : A ⟶ B) (j : D ⟶ C) [Mono j]
    (ground : j ≫ p = q ≫ v) (marks : t ≫ j = v ≫ s) : IsPullback t v j s := by
  refine IsPullback.of_isLimit' ⟨marks⟩ ?_
  refine PullbackCone.IsLimit.mk _ (fun c => c.fst ≫ q) ?_ ?_ ?_
  · intro c
    apply (cancel_mono j).mp
    have hg := congrArg (fun a => a ≫ p) c.condition
    have hc : c.fst ≫ q ≫ v = c.snd := by
      simpa only [Category.assoc, ground, ps, Category.comp_id] using hg
    calc
      (c.fst ≫ q) ≫ t ≫ j = (c.fst ≫ q ≫ v) ≫ s := by rw [marks]; simp [Category.assoc]
      _ = c.snd ≫ s := by rw [hc]
      _ = c.fst ≫ j := c.condition.symm
  · intro c
    have h := congrArg (fun a => a ≫ p) c.condition
    simpa only [Category.assoc, ground, ps, Category.comp_id] using h
  · intro c k ht hv
    rw [← ht, Category.assoc, tq, Category.comp_id]

theorem beta_isIso_congr {B C B' C' : Scheme.{0}} (σ : B ⟶ C) (τ : B' ⟶ C')
    {f f' : C' ⟶ C} {g g' : B' ⟶ B} (hf : f = f') (hg : g = g')
    (h : τ ≫ f = g ≫ σ) (h' : τ ≫ f' = g' ≫ σ) :
    IsIso (Comparison.beta σ τ f g h) ↔ IsIso (Comparison.beta σ τ f' g' h') := by
  subst f'
  subst g'
  rfl

end WP.Geometry.SectionConormal.BaseChange

namespace WP.Geometry.GlobalConormal.BaseChange
open WP.Geometry WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.SectionConormal.BaseChange WP.Geometry.GlobalFourMarked WP.Geometry.GlobalStability
open WP.Geometry.GlobalConormal WP.Geometry.ProjectiveNodeComponents WP.Geometry.ThreePatchBase
open WP.Geometry.SectionConormal.PolynomialKernel
variable (K : Type) [Field K]

def polynomialGround (R : Type) [CommRing R] : PolynomialKernel.Curve R ⟶ PolynomialKernel.Base R :=
  Spec.map (CommRingCat.ofHom (algebraMap R (Polynomial R)))

@[reassoc] theorem markedChart_ground (i : Fin 3) (j : Fin 4) :
    markedChart K i j ≫ projection K = polynomialGround (MarkedRing K) ≫ localBase K i := by
  rw [markedChart, Category.assoc, local_triangle, ← Category.assoc,
    OriginalMarkedCartier.markedPolynomialChart_ground, Category.assoc]
  rfl

section AffineChange
variable {T : Scheme.{0}} (g : T ⟶ projectiveLine K)
  (R : Type) [CommRing R] (v : PolynomialKernel.Base R ⟶ T) [IsOpenImmersion v]
  (i : Fin 3) (φ : MarkedRing K →+* R)
  (base_triangle : v ≫ g = PolynomialKernel.baseMap φ ≫ localBase K i)

/-- The unchanged polynomial tensor comparison supplies both actual projections. -/
theorem polynomialSquare :
    IsPullback (PolynomialKernel.curveMap φ) (polynomialGround R)
      (polynomialGround (MarkedRing K)) (PolynomialKernel.baseMap φ) := by
  let : Algebra (MarkedRing K) R := φ.toAlgebra
  let e := NonzeroProjectiveLine.genericPolynomialFibreIso (MarkedRing K) R
  refine IsPullback.of_iso_pullback ?_ e.symm ?_ ?_
  · constructor
    dsimp [PolynomialKernel.curveMap, polynomialGround, PolynomialKernel.baseMap]
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    simp
  · exact NonzeroProjectiveLine.genericPolynomialFibreIso_inv_fst (MarkedRing K) R
  · exact NonzeroProjectiveLine.genericPolynomialFibreIso_inv_snd (MarkedRing K) R

omit [IsOpenImmersion v] in
include base_triangle in
theorem polynomialFamilySquare (j : Fin 4) :
    IsPullback (PolynomialKernel.curveMap φ) (polynomialGround R)
      (markedChart K i j ≫ projection K) (v ≫ g) := by
  rw [markedChart_ground, base_triangle]
  exact isPullback_comp_mono (polynomialSquare K R φ) (localBase K i)

def chartToLocal (j : Fin 4) : PolynomialKernel.Curve R ⟶
    pullback (projection K) (v ≫ g) :=
  pullback.lift (PolynomialKernel.curveMap φ ≫ markedChart K i j) (polynomialGround R)
    ((polynomialFamilySquare K g R v i φ base_triangle j).w)

instance chartToLocal_open (j : Fin 4) :
    IsOpenImmersion (chartToLocal K g R v i φ base_triangle j) := by
  have hp : IsPullback (PolynomialKernel.curveMap φ)
      (chartToLocal K g R v i φ base_triangle j) (markedChart K i j)
      (pullback.fst (projection K) (v ≫ g)) := by
    apply IsPullback.of_bot ?_ (pullback.lift_fst _ _ _).symm
      (IsPullback.of_hasPullback (projection K) (v ≫ g))
    simpa only [chartToLocal, pullback.lift_snd] using
      polynomialFamilySquare K g R v i φ base_triangle j
  exact MorphismProperty.of_isPullback (P := @IsOpenImmersion) hp inferInstance

def localToChanged : pullback (projection K) (v ≫ g) ⟶ Changed K g :=
  (Prestable.iteratedPullbackIso (projection K) g v).inv ≫
    pullback.fst (changedProjection K g) v
instance localToChanged_open : IsOpenImmersion (localToChanged K g R v) := by
  dsimp only [localToChanged]
  infer_instance

omit [IsOpenImmersion v] in
@[reassoc] theorem localToChanged_total : localToChanged K g R v ≫
    pullback.fst (projection K) g = pullback.fst (projection K) (v ≫ g) := by
  change (Prestable.iteratedPullbackIso (projection K) g v).inv ≫
    pullback.fst (pullback.snd (projection K) g) v ≫ pullback.fst (projection K) g = _
  rw [← Prestable.iteratedPullbackIso_fst (projection K) g v, Iso.inv_hom_id_assoc]

omit [IsOpenImmersion v] in
@[reassoc] theorem localToChanged_ground : localToChanged K g R v ≫ changedProjection K g =
    pullback.snd (projection K) (v ≫ g) ≫ v := by
  rw [localToChanged, Category.assoc, pullback.condition]
  change (Prestable.iteratedPullbackIso (projection K) g v).inv ≫
    pullback.snd (pullback.snd (projection K) g) v ≫ v = _
  rw [← Prestable.iteratedPullbackIso_snd (projection K) g v]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- An actual open polynomial chart in the literal arbitrary-base PB family. -/
def changedPolynomialChart (j : Fin 4) : PolynomialKernel.Curve R ⟶ Changed K g :=
  chartToLocal K g R v i φ base_triangle j ≫ localToChanged K g R v
instance changedPolynomialChart_open (j : Fin 4) :
    IsOpenImmersion (changedPolynomialChart K g R v i φ base_triangle j) := by
  dsimp only [changedPolynomialChart]
  infer_instance

omit [IsOpenImmersion v] in
@[reassoc] theorem changedPolynomialChart_total (j : Fin 4) :
    changedPolynomialChart K g R v i φ base_triangle j ≫ pullback.fst (projection K) g =
      PolynomialKernel.curveMap φ ≫ markedChart K i j := by
  rw [changedPolynomialChart, Category.assoc, localToChanged_total]
  exact pullback.lift_fst _ _ _

omit [IsOpenImmersion v] in
@[reassoc] theorem changedPolynomialChart_ground (j : Fin 4) :
    changedPolynomialChart K g R v i φ base_triangle j ≫ changedProjection K g =
      polynomialGround R ≫ v := by
  rw [changedPolynomialChart, Category.assoc, localToChanged_ground, ← Category.assoc]
  rw [chartToLocal, pullback.lift_snd]


/-- The polynomial origin is the true section of its actual ground map. -/
theorem polynomialMark_ground (d : R) : PolynomialKernel.mark R d ≫ polynomialGround R = 𝟙 _ := by
  rw [PolynomialKernel.mark, polynomialGround, ← Spec.map_comp]
  have e : CommRingCat.ofHom (algebraMap R (Polynomial R)) ≫
      CommRingCat.ofHom (evalRingHom d) = 𝟙 (CommRingCat.of R) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    simp
  rw [e, Spec.map_id]

omit [IsOpenImmersion v] in
@[reassoc] theorem changedPolynomialChart_mark (j : Fin 4) :
    PolynomialKernel.mark R (φ (safeValue K (SmoothParameterChanges.labelPermutation i j))) ≫
      changedPolynomialChart K g R v i φ base_triangle j = v ≫ changedMark K g j := by
  apply pullback.hom_ext
  · simp only [Category.assoc]
    rw [changedPolynomialChart_total, ← Category.assoc,
      PolynomialKernel.mark_triangle, Category.assoc]
    change PolynomialKernel.baseMap φ ≫ evalSection K i j ≫ markedChart K i j = _
    rw [markedChart_section, ← Category.assoc, ← base_triangle, Category.assoc,
      changedMark_total]
  · change PolynomialKernel.mark R (φ (safeValue K (SmoothParameterChanges.labelPermutation i j))) ≫
      changedPolynomialChart K g R v i φ base_triangle j ≫ changedProjection K g =
        (v ≫ changedMark K g j) ≫ changedProjection K g
    simp only [Category.assoc]
    rw [changedPolynomialChart_ground, ← Category.assoc, polynomialMark_ground,
      Category.id_comp, changedMark_ground, Category.comp_id]

theorem changedPolynomialChart_isPullback (j : Fin 4) :
    IsPullback
      (PolynomialKernel.mark R (φ (safeValue K (SmoothParameterChanges.labelPermutation i j)))) v
      (changedPolynomialChart K g R v i φ base_triangle j) (changedMark K g j) :=
  sectionChart_isPullback (changedProjection K g) (changedMark K g j) (changedMark_ground K g j)
    (polynomialGround R) _ (polynomialMark_ground R _) v _
    (changedPolynomialChart_ground K g R v i φ base_triangle j)
    (changedPolynomialChart_mark K g R v i φ base_triangle j)

/-- The original global ideal comparison is invertible on each actual polynomial section chart. -/
theorem changedIdealComparison_chart_isIso (j : Fin 4) :
    IsIso ((Scheme.Modules.pullback
      (changedPolynomialChart K g R v i φ base_triangle j)).map (changedIdealComparison K g j)) :=
    by
  let σ := sectionMap K j
  let τ := changedMark K g j
  let ε := PolynomialKernel.mark R (φ (safeValue K (SmoothParameterChanges.labelPermutation i j)))
  let ε₀ := evalSection K i j
  let f := pullback.fst (projection K) g
  let a := changedPolynomialChart K g R v i φ base_triangle j
  let b := PolynomialKernel.curveMap φ
  let u := PolynomialKernel.baseMap φ
  let l := markedChart K i j
  let w := localBase K i
  have h₀ : ε₀ ≫ l = w ≫ σ := markedChart_section K i j
  have h₁ : ε ≫ b = u ≫ ε₀ := PolynomialKernel.mark_triangle φ _
  have h₂ : τ ≫ f = g ≫ σ := changedMark_total K g j
  have h₃ : ε ≫ a = v ≫ τ := changedPolynomialChart_mark K g R v i φ base_triangle j
  have ho : IsIso (beta σ ε₀ l w h₀) := CanonicalCharts.localIdealComparison_isIso K i j
  have hp : IsIso (beta ε₀ ε b u h₁) := PolynomialKernel.beta_isIso φ _
  have hn : IsIso (beta τ ε a v h₃) :=
    SectionConormal.BaseChange.openBeta_isIso τ ε a v h₃
      (changedPolynomialChart_isPullback K g R v i φ base_triangle j)
  have hOld : IsIso (beta σ ε (b ≫ l) (u ≫ w)
      (compositeSquare σ ε₀ ε l w h₀ b u h₁)) := by
    rw [← beta_comp σ ε₀ ε l w h₀ b u h₁]
    infer_instance
  have hNew : IsIso (beta σ ε (a ≫ f) (v ≫ g)
      (compositeSquare σ τ ε f g h₂ a v h₃)) := by
    exact (beta_isIso_congr σ ε
      (changedPolynomialChart_total K g R v i φ base_triangle j).symm
      base_triangle.symm _ _).mp hOld
  have hComp : IsIso ((Scheme.Modules.pullbackComp a f).inv.app (ideal σ) ≫
      (Scheme.Modules.pullback a).map (beta σ τ f g h₂) ≫ beta τ ε a v h₃) := by
    rw [beta_comp σ τ ε f g h₂ a v h₃]
    exact hNew
  have hRight : IsIso ((Scheme.Modules.pullback a).map (beta σ τ f g h₂) ≫
      beta τ ε a v h₃) :=
    IsIso.of_isIso_comp_left ((Scheme.Modules.pullbackComp a f).inv.app (ideal σ)) _
  change IsIso ((Scheme.Modules.pullback a).map (beta σ τ f g h₂))
  exact IsIso.of_isIso_comp_right _ (beta τ ε a v h₃)

include base_triangle in
/-- The original conormal comparison is Iso on the refined base chart, with all stock kappas. -/
theorem changedPsiComparison_chart_isIso (j : Fin 4) :
    IsIso ((Scheme.Modules.pullback v).map (changedPsiComparison K g j)) := by
  have hi := changedIdealComparison_chart_isIso K g R v i φ base_triangle j
  have hp := isIso_iterated_pullback_of_comp_eq v (changedMark K g j)
    (PolynomialKernel.mark R (φ (safeValue K (SmoothParameterChanges.labelPermutation i j))))
    (changedPolynomialChart K g R v i φ base_triangle j)
    (changedPolynomialChart_mark K g R v i φ base_triangle j).symm (changedIdealComparison K g j)
  change IsIso ((Scheme.Modules.pullback v).map
    ((Scheme.Modules.pullback (changedMark K g j)).map
      (beta (sectionMap K j) (changedMark K g j) (pullback.fst (projection K) g) g
        (changedMark_total K g j)))) at hp
  unfold changedPsiComparison Comparison.conormalMap
  simp only [Functor.map_comp]
  infer_instance

/-- The new section's actual idealData has the genuine monic polynomial generator. -/
theorem changedKernel_principal (j : Fin 4) :
    ((changedMark K g j).ker.comap
      (changedPolynomialChart K g R v i φ base_triangle j)).ideal
        ⟨⊤, isAffineOpen_top (PolynomialKernel.Curve R)⟩ =
    Ideal.span {PolynomialKernel.equation R
      (φ (safeValue K (SmoothParameterChanges.labelPermutation i j)))} := by
  rw [OriginalMarkedCartier.kernel_comap_of_isPullback (changedMark K g j)
    (changedPolynomialChart K g R v i φ base_triangle j) _ v
    (changedPolynomialChart_isPullback K g R v i φ base_triangle j)]
  exact PolynomialKernel.equation_principal R _

/-- Independent principal frame of the actual new SINGLE kernel on its real changed chart. -/
def changedKernel_frame (j : Fin 4) :
    unit (PolynomialKernel.Curve R) ≅ chartIdeal (changedMark K g j)
      (changedPolynomialChart K g R v i φ base_triangle j) :=
  principalChartKernelIso _ _ _ (changedKernel_principal K g R v i φ base_triangle j)
    (PolynomialKernel.equation_regular R _)

/-- Canonical open restriction sends the independently defined new principal basis to its basis. -/
theorem changedKernel_frame_whole (j : Fin 4) :
    (changedKernel_frame K g R v i φ base_triangle j).hom ≫
      (Scheme.Modules.restrictFunctorIsoPullback
        (changedPolynomialChart K g R v i φ base_triangle j)).hom.app (ideal (changedMark K g j)) ≫
      beta (changedMark K g j)
        (PolynomialKernel.mark R (φ (safeValue K (SmoothParameterChanges.labelPermutation i j))))
        (changedPolynomialChart K g R v i φ base_triangle j) v
        (changedPolynomialChart_mark K g R v i φ base_triangle j) =
    (PolynomialKernel.frame R
      (φ (safeValue K (SmoothParameterChanges.labelPermutation i j)))).hom := by
  apply (cancel_mono (inclusion
    (PolynomialKernel.mark R (φ (safeValue K (SmoothParameterChanges.labelPermutation i j)))))).mp
  simp only [Category.assoc]
  rw [SectionConormal.BaseChange.openBeta_inclusion]
  apply Scheme.Modules.hom_ext
  intro U
  ext r
  change (chartInclusion (changedMark K g j)
    (changedPolynomialChart K g R v i φ base_triangle j)).app U
      ((changedKernel_frame K g R v i φ base_triangle j).hom.app U r) = _
  rw [show (changedKernel_frame K g R v i φ base_triangle j).hom =
    principalChartKernelMap _ _ _ (changedKernel_principal K g R v i φ base_triangle j) from rfl]
  change (chartInclusion (changedMark K g j)
    (changedPolynomialChart K g R v i φ base_triangle j)).app U
      ((principalChartKernelMap _ _ _
        (changedKernel_principal K g R v i φ base_triangle j)).val.app (op U) r) =
    (inclusion (PolynomialKernel.mark R
      (φ (safeValue K (SmoothParameterChanges.labelPermutation i j))))).app U
      ((PolynomialKernel.frame R
        (φ (safeValue K (SmoothParameterChanges.labelPermutation i j)))).hom.app U r)
  rw [principalChartKernelMap_inclusion, PolynomialKernel.frame_inclusion]


end AffineChange
end WP.Geometry.GlobalConormal.BaseChange


namespace WP.Geometry.SectionConormal.BaseChange
theorem isIso_of_scheme_restrictions.{u} {X : Scheme.{u}} {ι : Type*} {M N : X.Modules} (t : M ⟶ N)
    (U : ι → X.Opens) (hU : iSup U = ⊤)
    (ht : ∀ i, IsIso ((Scheme.Modules.restrictFunctor (U i).ι).map t)) : IsIso t := by
  have hOver (i : ι) : IsIso ((SheafOfModules.overFunctor X.ringCatSheaf (U i)).map t) := by
    have := ht i
    have e := (Scheme.Modules.overFunctorEquiv (U i)).hom.naturality t
    have hComp : IsIso ((Scheme.Modules.overEquiv (U i)).functor.map
        ((SheafOfModules.overFunctor X.ringCatSheaf (U i)).map t) ≫
          (Scheme.Modules.overFunctorEquiv (U i)).hom.app N) := by
      change IsIso (((SheafOfModules.overFunctor X.ringCatSheaf (U i) ⋙
        (Scheme.Modules.overEquiv (U i)).functor).map t) ≫
          (Scheme.Modules.overFunctorEquiv (U i)).hom.app N)
      rw [e]
      infer_instance
    have : IsIso ((Scheme.Modules.overEquiv (U i)).functor.map
        ((SheafOfModules.overFunctor X.ringCatSheaf (U i)).map t)) :=
      IsIso.of_isIso_comp_right _ ((Scheme.Modules.overFunctorEquiv (U i)).hom.app N)
    exact isIso_of_reflects_iso _ (Scheme.Modules.overEquiv (U i)).functor
  have hSheaf : IsIso ((SheafOfModules.toSheaf X.ringCatSheaf).map t) := by
    apply Sheaf.isIso_of_coversTop ((Opens.coversTop_iff X U).mpr hU)
    intro i
    have := hOver i
    change IsIso ((SheafOfModules.toSheaf (X.ringCatSheaf.over (U i))).map
      ((SheafOfModules.overFunctor X.ringCatSheaf (U i)).map t))
    infer_instance
  have : IsIso ((Scheme.Modules.toPresheaf X).map t) := by
    change IsIso ((sheafToPresheaf _ AddCommGrpCat.{u}).map
      ((SheafOfModules.toSheaf X.ringCatSheaf).map t))
    infer_instance
  exact isIso_of_reflects_iso t (Scheme.Modules.toPresheaf X)


/-- True module pullback along all components of an open cover detects isomorphisms. -/
theorem isIso_of_openCover_pullbacks {T : Scheme.{0}} (𝒰 : T.OpenCover)
    {M N : T.Modules} (a : M ⟶ N)
    (h : ∀ i, IsIso ((Scheme.Modules.pullback (𝒰.f i)).map a)) : IsIso a := by
  let U (i : 𝒰.I₀) := (𝒰.f i).opensRange
  apply isIso_of_scheme_restrictions a U 𝒰.iSup_opensRange
  intro i
  let e := IsOpenImmersion.isoOfRangeEq (𝒰.f i) (U i).ι
    (by rw [Scheme.Opens.range_ι]; rfl)
  have he : e.inv ≫ 𝒰.f i = (U i).ι := IsOpenImmersion.isoOfRangeEq_inv_fac _ _ _
  have hi := h i
  have hx : IsIso ((Scheme.Modules.pullback e.inv).map ((Scheme.Modules.pullback (𝒰.f i)).map a)) :=
    inferInstance
  have hy : IsIso ((Scheme.Modules.pullback (U i).ι).map a) :=
    (NatIso.isIso_map_iff
      (Scheme.Modules.pullbackComp e.inv (𝒰.f i) ≪≫ Scheme.Modules.pullbackCongr he) a).mp hx
  exact (NatIso.isIso_map_iff (Scheme.Modules.restrictFunctorIsoPullback (U i).ι) a).mpr hy

end WP.Geometry.SectionConormal.BaseChange

namespace WP.Geometry.GlobalConormal.BaseChange
open WP.Geometry WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.SectionConormal.BaseChange WP.Geometry.GlobalFourMarked WP.Geometry.GlobalStability
open WP.Geometry.GlobalConormal WP.Geometry.ProjectiveNodeComponents WP.Geometry.ThreePatchBase
variable (K : Type) [Field K] {T : Scheme.{0}} (g : T ⟶ projectiveLine K)

abbrev pulledBaseCover : T.OpenCover := (threePatchCover K).pullback₁ g
def affineBaseCover : T.AffineOpenCover := (pulledBaseCover K g).affineRefinement
abbrev CoverIndex := (affineBaseCover K g).I₀
abbrev coverRing (a : CoverIndex K g) : CommRingCat := (affineBaseCover K g).X a

def coverBaseMap (a : CoverIndex K g) : PolynomialKernel.Base (coverRing K g a) ⟶ T :=
  (affineBaseCover K g).f a
instance coverBaseMap_open (a : CoverIndex K g) : IsOpenImmersion (coverBaseMap K g a) :=
  (affineBaseCover K g).map_prop a

def coverPatchIndex (a : CoverIndex K g) : Fin 3 :=
  ((pulledBaseCover K g).fromAffineRefinement).s₀ a

def coverToPatch (a : CoverIndex K g) :
    PolynomialKernel.Base (coverRing K g a) ⟶ BaseAffine K :=
  ((pulledBaseCover K g).fromAffineRefinement).h₀ a ≫
    (threePatchCover K).pullbackHom g (coverPatchIndex K g a)

@[reassoc] theorem coverBaseMap_triangle (a : CoverIndex K g) :
    coverBaseMap K g a ≫ g = coverToPatch K g a ≫ localBase K (coverPatchIndex K g a) := by
  change (affineBaseCover K g).f a ≫ g =
    (((pulledBaseCover K g).fromAffineRefinement).h₀ a ≫
      (threePatchCover K).pullbackHom g (coverPatchIndex K g a)) ≫
        (threePatchCover K).f (coverPatchIndex K g a)
  rw [Category.assoc, Scheme.Cover.pullbackHom_map, ← Category.assoc]
  have he : (pulledBaseCover K g).fromAffineRefinement.h₀ a ≫
      (pulledBaseCover K g).f (coverPatchIndex K g a) = (affineBaseCover K g).f a :=
    (pulledBaseCover K g).fromAffineRefinement.w₀ a
  exact (congrArg (fun f => f ≫ g) he).symm

/-- The coefficient map is actually extracted from the original affine cover lift. -/
def coverCoefficientMap (a : CoverIndex K g) : MarkedRing K →+* coverRing K g a :=
  (Spec.preimage (coverToPatch K g a)).hom

@[reassoc] theorem coverCoefficientMap_triangle (a : CoverIndex K g) :
    coverBaseMap K g a ≫ g = PolynomialKernel.baseMap (coverCoefficientMap K g a) ≫
      localBase K (coverPatchIndex K g a) := by
  change coverBaseMap K g a ≫ g = Spec.map (Spec.preimage (coverToPatch K g a)) ≫ _
  rw [Spec.map_preimage]
  exact coverBaseMap_triangle K g a

/-- SAME original canonical conormal comparison after arbitrary Scheme base change. -/
theorem changedPsiComparison_isIso (j : Fin 4) : IsIso (changedPsiComparison K g j) := by
  apply isIso_of_openCover_pullbacks (affineBaseCover K g).openCover
  intro a
  exact changedPsiComparison_chart_isIso K g (coverRing K g a) (coverBaseMap K g a)
    (coverPatchIndex K g a) (coverCoefficientMap K g a) (coverCoefficientMap_triangle K g a) j

/-- The isomorphism is the original comparison, not a replacement chosen from local frames. -/
def changedPsiIso (j : Fin 4) :
    (Scheme.Modules.pullback g).obj (psiCandidate K j) ≅ changedPsiCandidate K g j := by
  have := changedPsiComparison_isIso K g j
  exact asIso (changedPsiComparison K g j)

@[simp] theorem changedPsiIso_hom (j : Fin 4) :
    (changedPsiIso K g j).hom = changedPsiComparison K g j := rfl

end WP.Geometry.GlobalConormal.BaseChange


namespace WP.Geometry.GlobalConormal.CanonicalCharts
open WP.Geometry WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.GlobalConormal WP.Geometry.GlobalFourMarked
variable (K : Type) [Field K]

/-- Canonical restriction also preserves the original parent package's specified principal frame. -/
theorem localIdealComparison_frame_whole (i : Fin 3) (j : Fin 4) :
    (singleIdeal_chartFrame K i j).hom ≫
      (Scheme.Modules.restrictFunctorIsoPullback (markedChart K i j)).hom.app (singleIdeal K j) ≫
      localIdealComparison K i j =
    (PolynomialKernel.frame (MarkedRing K)
      (safeValue K (SmoothParameterChanges.labelPermutation i j))).hom := by
  apply (cancel_mono (inclusion (evalSection K i j))).mp
  simp only [localIdealComparison, Category.assoc]
  rw [SectionConormal.BaseChange.openBeta_inclusion]
  apply Scheme.Modules.hom_ext
  intro U
  ext r
  change (chartInclusion (sectionMap K j) (markedChart K i j)).app U
    ((singleIdeal_chartFrame K i j).hom.app U r) =
    (inclusion (PolynomialKernel.mark (MarkedRing K)
      (safeValue K (SmoothParameterChanges.labelPermutation i j)))).app U
      ((PolynomialKernel.frame (MarkedRing K)
        (safeValue K (SmoothParameterChanges.labelPermutation i j))).hom.app U r)
  rw [singleIdeal_chartFrame_inclusion, PolynomialKernel.frame_inclusion]
  rfl

end WP.Geometry.GlobalConormal.CanonicalCharts
