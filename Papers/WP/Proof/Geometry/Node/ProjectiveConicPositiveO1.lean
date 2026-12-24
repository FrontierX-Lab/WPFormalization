import Papers.WP.Proof.Geometry.Node.ProjectiveSmoothingPlaneEmbedding
import Papers.WP.Proof.Geometry.Node.ThreeChartUnitLineSheaf
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree

/-! Positive O(1) on the actual plane and the unchanged smoothing, from degree-one coordinates. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Geometry.ProjectiveConicO1
open AlgebraicGeometry CategoryTheory Opposite HomogeneousLocalization TopologicalSpace
open scoped WP.Geometry.ProjectiveSmoothing

section Graded
variable {A σ : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜] (x : Fin 3 → A) (hx : ∀ i, x i ∈ 𝒜 1)

abbrev coordinateOpen (i : Fin 3) : (Proj 𝒜).Opens := Proj.basicOpen 𝒜 (x i)

def ratio (i j : Fin 3) : Γ(Proj 𝒜, coordinateOpen 𝒜 x i) :=
  Proj.awayToSection 𝒜 (x i) (Away.mk 𝒜 (hx i) 1 (x j) (by simpa using hx j))

def ratioOn (W : (Proj 𝒜).Opens) (i j : Fin 3) (hi : W ≤ coordinateOpen 𝒜 x i) :
    Γ(Proj 𝒜, W) := ThreeChartLineSheaf.res (Proj 𝒜) hi (ratio 𝒜 x hx i j)

theorem ratioOn_restrict {W V : (Proj 𝒜).Opens} (h : V ≤ W) (i j : Fin 3)
    (hi : W ≤ coordinateOpen 𝒜 x i) :
    ThreeChartLineSheaf.res (Proj 𝒜) h (ratioOn 𝒜 x hx W i j hi) =
      ratioOn 𝒜 x hx V i j (h.trans hi) :=
  ThreeChartLineSheaf.res_res (Proj 𝒜) h hi _

theorem ratioOn_self (W : (Proj 𝒜).Opens) (i : Fin 3)
    (hi : W ≤ coordinateOpen 𝒜 x i) : ratioOn 𝒜 x hx W i i hi = 1 := by
  apply Subtype.ext
  funext p
  apply HomogeneousLocalization.val_injective
  let : p.1.asHomogeneousIdeal.toIdeal.IsPrime := p.1.isPrime
  dsimp [ratioOn, ratio, ThreeChartLineSheaf.res, TwoOpenLineSheaf.res]
  erw [Proj.res_apply, ProjectiveSpectrum.Proj.awayToSection_apply,
    HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_one]
  erw [Localization.mk_eq_mk', IsLocalization.map_mk']
  simp only [RingHom.id_apply, pow_one]
  change IsLocalization.mk' (M := p.1.asHomogeneousIdeal.toIdeal.primeCompl)
      (Localization p.1.asHomogeneousIdeal.toIdeal.primeCompl)
      (x i) ⟨x i, hi p.property⟩ = 1
  exact IsLocalization.mk'_self (M := p.1.asHomogeneousIdeal.toIdeal.primeCompl) _
    (hi p.property)

theorem ratioOn_cocycle (W : (Proj 𝒜).Opens) (i j k : Fin 3)
    (hi : W ≤ coordinateOpen 𝒜 x i) (hj : W ≤ coordinateOpen 𝒜 x j) :
    ratioOn 𝒜 x hx W i j hi * ratioOn 𝒜 x hx W j k hj =
      ratioOn 𝒜 x hx W i k hi := by
  apply Subtype.ext
  funext p
  apply HomogeneousLocalization.val_injective
  let : p.1.asHomogeneousIdeal.toIdeal.IsPrime := p.1.isPrime
  dsimp [ratioOn, ratio, ThreeChartLineSheaf.res, TwoOpenLineSheaf.res]
  erw [Proj.mul_apply]
  rw [HomogeneousLocalization.val_mul]
  erw [Proj.res_apply, Proj.res_apply, Proj.res_apply,
    ProjectiveSpectrum.Proj.awayToSection_apply,
    ProjectiveSpectrum.Proj.awayToSection_apply,
    ProjectiveSpectrum.Proj.awayToSection_apply,
    HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk,
    HomogeneousLocalization.Away.val_mk]
  simp only [Localization.mk_eq_mk', IsLocalization.map_mk', RingHom.id_apply, pow_one]
  change IsLocalization.mk' (M := p.1.asHomogeneousIdeal.toIdeal.primeCompl)
      (Localization p.1.asHomogeneousIdeal.toIdeal.primeCompl)
      (x j) ⟨x i, hi p.property⟩ *
    IsLocalization.mk' (M := p.1.asHomogeneousIdeal.toIdeal.primeCompl)
      (Localization p.1.asHomogeneousIdeal.toIdeal.primeCompl)
      (x k) ⟨x j, hj p.property⟩ =
    IsLocalization.mk' (M := p.1.asHomogeneousIdeal.toIdeal.primeCompl)
      (Localization p.1.asHomogeneousIdeal.toIdeal.primeCompl)
      (x k) ⟨x i, hi p.property⟩
  rw [← IsLocalization.mk'_mul, IsLocalization.mk'_eq_iff_eq]
  congr 1
  simp only [Submonoid.coe_mul]
  ring

def positiveUnit (i j : Fin 3) :
    Γ(Proj 𝒜, coordinateOpen 𝒜 x i ⊓ coordinateOpen 𝒜 x j)ˣ where
  val := ratioOn 𝒜 x hx _ j i inf_le_right
  inv := ratioOn 𝒜 x hx _ i j inf_le_left
  val_inv := by rw [ratioOn_cocycle, ratioOn_self]
  inv_val := by rw [ratioOn_cocycle, ratioOn_self]

theorem positiveMultiplier (W : (Proj 𝒜).Opens) (i j : Fin 3)
    (hi : W ≤ coordinateOpen 𝒜 x i) (hj : W ≤ coordinateOpen 𝒜 x j) :
    ThreeChartLineSheaf.multiplier (Proj 𝒜) (coordinateOpen 𝒜 x) (positiveUnit 𝒜 x hx)
        W i j hi hj = ratioOn 𝒜 x hx W j i hj := by
  exact ratioOn_restrict 𝒜 x hx (le_inf hi hj) j i inf_le_right

theorem positiveUnit_cocycle : ThreeChartLineSheaf.Cocycle (Proj 𝒜)
    (coordinateOpen 𝒜 x) (positiveUnit 𝒜 x hx) := by
  intro W i j k hi hj hk
  apply Units.ext
  change ThreeChartLineSheaf.multiplier _ _ _ W i j hi hj *
    ThreeChartLineSheaf.multiplier _ _ _ W j k hj hk =
      ThreeChartLineSheaf.multiplier _ _ _ W i k hi hk
  rw [positiveMultiplier, positiveMultiplier, positiveMultiplier, mul_comm, ratioOn_cocycle]

abbrev positiveSheaf : (Proj 𝒜).Modules :=
  ThreeChartLineSheaf.lineSheaf (Proj 𝒜) (coordinateOpen 𝒜 x) (positiveUnit 𝒜 x hx)

theorem positiveSheaf_locallyFree (hcover : (⨆ i, coordinateOpen 𝒜 x i) = ⊤) :
    (positiveSheaf 𝒜 x hx).IsLocallyFree :=
  ThreeChartLineSheaf.lineSheaf_locallyFree _ _ _ (positiveUnit_cocycle 𝒜 x hx) hcover

def homogeneousSection (k : Fin 3) : Γ(positiveSheaf 𝒜 x hx, ⊤) :=
  ⟨fun i => ratioOn 𝒜 x hx _ i k inf_le_right, by
    intro i j
    change ThreeChartLineSheaf.res _ _ (ratioOn _ _ _ _ j k _) =
      _ * ThreeChartLineSheaf.res _ _ (ratioOn _ _ _ _ i k _)
    rw [ratioOn_restrict, ratioOn_restrict, positiveMultiplier, ratioOn_cocycle]⟩

theorem homogeneousSection_local (k i : Fin 3) (W : (Proj 𝒜).Opens)
    (hi : W ≤ coordinateOpen 𝒜 x i) :
    ThreeChartLineSheaf.localFrame _ _ _ (positiveUnit_cocycle 𝒜 x hx) i W hi
      (ThreeChartLineSheaf.restrict _ _ _ le_top (homogeneousSection 𝒜 x hx k)) =
      ratioOn 𝒜 x hx W i k hi := by
  change ThreeChartLineSheaf.res _ _ (ThreeChartLineSheaf.res _ _ (ratioOn _ _ _ _ i k _)) = _
  rw [ratioOn_restrict, ratioOn_restrict]

theorem homogeneousSection_generates (i : Fin 3) (W : (Proj 𝒜).Opens)
    (hi : W ≤ coordinateOpen 𝒜 x i) (a : Γ(positiveSheaf 𝒜 x hx, W)) :
    ∃ r : Γ(Proj 𝒜, W), a = r •
      ThreeChartLineSheaf.restrict _ _ _ le_top (homogeneousSection 𝒜 x hx i) := by
  let e := ThreeChartLineSheaf.localFrame _ _ _ (positiveUnit_cocycle 𝒜 x hx) i W hi
  refine ⟨e a, e.injective ?_⟩
  erw [e.map_smul]
  rw [homogeneousSection_local, ratioOn_self, smul_eq_mul, mul_one]

def positiveSheaf_restrictIso (i : Fin 3) :
    (positiveSheaf 𝒜 x hx).restrict (coordinateOpen 𝒜 x i).ι ≅
      SheafOfModules.unit (coordinateOpen 𝒜 x i).toScheme.ringCatSheaf :=
  ((Scheme.Modules.overFunctorEquiv (coordinateOpen 𝒜 x i)).app _).symm ≪≫
    (Scheme.Modules.overEquiv (coordinateOpen 𝒜 x i)).functor.mapIso
      (ThreeChartLineSheaf.localSheafIso _ _ _ (positiveUnit_cocycle 𝒜 x hx) i) ≪≫
    TopologicalSpace.Opens.sheafOfModulesEquivOverUnit _ _

def tautologicalFrame (W : (Proj 𝒜).Opens) (i : Fin 3)
    (hi : W ≤ coordinateOpen 𝒜 x i) : Fin 3 → Γ(Proj 𝒜, W) :=
  fun k => ratioOn 𝒜 x hx W i k hi

theorem tautologicalFrame_transition (W : (Proj 𝒜).Opens) (i j : Fin 3)
    (hi : W ≤ coordinateOpen 𝒜 x i) (hj : W ≤ coordinateOpen 𝒜 x j) :
    tautologicalFrame 𝒜 x hx W j hj =
      ratioOn 𝒜 x hx W j i hj • tautologicalFrame 𝒜 x hx W i hi := by
  funext k
  exact (ratioOn_cocycle 𝒜 x hx W j i k hj hi).symm

theorem dual_tautologicalFrame_transition (W : (Proj 𝒜).Opens) (i j : Fin 3)
    (hi : W ≤ coordinateOpen 𝒜 x i) (hj : W ≤ coordinateOpen 𝒜 x j)
    (ell : (Fin 3 → Γ(Proj 𝒜, W)) →ₗ[Γ(Proj 𝒜, W)] Γ(Proj 𝒜, W)) :
    ell (tautologicalFrame 𝒜 x hx W j hj) =
      ratioOn 𝒜 x hx W j i hj * ell (tautologicalFrame 𝒜 x hx W i hi) := by
  rw [tautologicalFrame_transition, map_smul, smul_eq_mul]

end Graded

variable (K : Type) [CommRing K]

abbrev planeO1 : (plane K).Modules :=
  positiveSheaf (ProjectiveSmoothing.ambientGrading K) MvPolynomial.X
    (MvPolynomial.isHomogeneous_X (ProjectiveSmoothing.Base K))

abbrev conicO1 : (conic K).Modules :=
  positiveSheaf (ProjectiveSmoothing.grading K) (ProjectiveSmoothing.variableClass K)
    (ProjectiveSmoothing.variableClass_degree_one K)

theorem planeO1_locallyFree : (planeO1 K).IsLocallyFree :=
  positiveSheaf_locallyFree _ _ _ (planeCharts_cover K)

theorem conicO1_locallyFree : (conicO1 K).IsLocallyFree :=
  positiveSheaf_locallyFree _ _ _ (ProjectiveSmoothing.standardCharts_cover K)

theorem embedding_ratio (i j : Fin 3) :
    (embedding K).appLE (planeChart K i) (ProjectiveSmoothing.standardChart K i) le_rfl
        (ratio (ProjectiveSmoothing.ambientGrading K) MvPolynomial.X
          (MvPolynomial.isHomogeneous_X (ProjectiveSmoothing.Base K)) i j) =
      ratio (ProjectiveSmoothing.grading K) (ProjectiveSmoothing.variableClass K)
        (ProjectiveSmoothing.variableClass_degree_one K) i j := by
  change (Proj.awayToSection (ProjectiveSmoothing.ambientGrading K) (MvPolynomial.X i) ≫
      (embedding K).appLE _ _ le_rfl)
      (Away.mk (ProjectiveSmoothing.ambientGrading K)
        (MvPolynomial.isHomogeneous_X (ProjectiveSmoothing.Base K) i) 1 (MvPolynomial.X j)
        (by simpa using MvPolynomial.isHomogeneous_X (ProjectiveSmoothing.Base K) j)) = _
  dsimp only [embedding]
  erw [Proj.awayToSection_comp_appLE (quotientGraded K) (quotientGraded_relevant K)
    (MvPolynomial.isHomogeneous_X (ProjectiveSmoothing.Base K) i)]
  change Proj.awayToSection _ _ (Away.map (quotientGraded K) _ _) = _
  rw [Away.map_mk]
  rfl

theorem embedding_ratioOn (W : (plane K).Opens) (V : (conic K).Opens)
    (hV : V ≤ embedding K ⁻¹ᵁ W) (i j : Fin 3) (hi : W ≤ planeChart K i) :
    (embedding K).appLE W V hV
        (ratioOn (ProjectiveSmoothing.ambientGrading K) MvPolynomial.X
          (MvPolynomial.isHomogeneous_X (ProjectiveSmoothing.Base K)) W i j hi) =
      ratioOn (ProjectiveSmoothing.grading K) (ProjectiveSmoothing.variableClass K)
        (ProjectiveSmoothing.variableClass_degree_one K) V i j
        (hV.trans ((Opens.map (embedding K).base).map (homOfLE hi)).le) := by
  change ((plane K).presheaf.map (homOfLE hi).op ≫ (embedding K).appLE W V hV) _ = _
  rw [Scheme.Hom.map_appLE]
  rw [← Scheme.Hom.appLE_map (embedding K) le_rfl
    (homOfLE (hV.trans ((Opens.map (embedding K).base).map (homOfLE hi)).le)).op]
  change ThreeChartLineSheaf.res _ _ ((embedding K).appLE _ _ le_rfl _) = _
  erw [embedding_ratio]
  rfl

theorem embedding_positiveUnit (i j : Fin 3) :
    Units.map ((embedding K).appLE (planeChart K i ⊓ planeChart K j)
        (ProjectiveSmoothing.standardChart K i ⊓ ProjectiveSmoothing.standardChart K j)
        le_rfl).hom.toMonoidHom
      (positiveUnit (ProjectiveSmoothing.ambientGrading K) MvPolynomial.X
        (MvPolynomial.isHomogeneous_X (ProjectiveSmoothing.Base K)) i j) =
      positiveUnit (ProjectiveSmoothing.grading K) (ProjectiveSmoothing.variableClass K)
        (ProjectiveSmoothing.variableClass_degree_one K) i j := by
  apply Units.ext
  exact embedding_ratioOn K _ _ le_rfl j i inf_le_right

abbrev planeCoordinate (i : Fin 3) : Γ(planeO1 K, ⊤) :=
  homogeneousSection (ProjectiveSmoothing.ambientGrading K) MvPolynomial.X
    (MvPolynomial.isHomogeneous_X (ProjectiveSmoothing.Base K)) i

abbrev conicCoordinate (i : Fin 3) : Γ(conicO1 K, ⊤) :=
  homogeneousSection (ProjectiveSmoothing.grading K) (ProjectiveSmoothing.variableClass K)
    (ProjectiveSmoothing.variableClass_degree_one K) i

theorem conicCoordinate_generates (i : Fin 3) (W : (conic K).Opens)
    (hi : W ≤ ProjectiveSmoothing.standardChart K i) (a : Γ(conicO1 K, W)) :
    ∃ r : Γ(conic K, W), a = r • ThreeChartLineSheaf.restrict _ _ _ le_top
      (conicCoordinate K i) := homogeneousSection_generates _ _ _ i W hi a

theorem planeCoordinate_generates (i : Fin 3) (W : (plane K).Opens)
    (hi : W ≤ planeChart K i) (a : Γ(planeO1 K, W)) :
    ∃ r : Γ(plane K, W), a = r • ThreeChartLineSheaf.restrict _ _ _ le_top
      (planeCoordinate K i) := homogeneousSection_generates _ _ _ i W hi a

def chartEmbedding (i : Fin 3) :
    (ProjectiveSmoothing.standardChart K i).toScheme ⟶ (planeChart K i).toScheme :=
  (embedding K).resLE _ _ le_rfl

/-- The actual chart pullback of the plane line sheaf is the independently constructed
conic chart line sheaf. A global glued pullback comparison is a separate obligation. -/
def chartModulePullbackIso (i : Fin 3) :
    (Scheme.Modules.pullback (chartEmbedding K i)).obj
        ((planeO1 K).restrict (planeChart K i).ι) ≅
      (conicO1 K).restrict (ProjectiveSmoothing.standardChart K i).ι := by
  letI : (Opens.map (chartEmbedding K i).base).Final := inferInstance
  letI : IsIso (SheafOfModules.pullbackObjUnitToUnit
      (chartEmbedding K i).toRingCatSheafHom) := inferInstance
  exact (Scheme.Modules.pullback (chartEmbedding K i)).mapIso
      (positiveSheaf_restrictIso _ _ _ i) ≪≫
    asIso (SheafOfModules.pullbackObjUnitToUnit (chartEmbedding K i).toRingCatSheafHom) ≪≫
    (positiveSheaf_restrictIso _ _ _ i).symm

end WP.Geometry.ProjectiveConicO1
