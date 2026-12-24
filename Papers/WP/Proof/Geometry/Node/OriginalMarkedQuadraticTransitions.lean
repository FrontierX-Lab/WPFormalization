import Papers.WP.Proof.Geometry.Node.OriginalMarkedIdealSheaf
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! Homogeneous frames on all THREE original projective charts and their actual pullbacks to U. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Geometry.OriginalMarkedCartier
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Scheme.IdealSheafData
open HomogeneousLocalization ProjectiveSmoothing ProjectiveMarkedSmoothing
  ProjectiveSmoothingSections
open scoped TensorProduct WP.Geometry.ProjectiveMarkedSmoothing WP.Geometry.GeneralFieldFibre
open scoped WP.Geometry.ProjectiveSmoothing WP.Geometry.ProjectiveZeroFiber

universe u
variable (K : Type u) [Field K]

abbrev wholeChart (i : Fin 3) := ProjectiveSmoothing.standardChart K i
abbrev wholeOverlap (i j : Fin 3) := wholeChart K i ⊓ wholeChart K j

def homogeneousRatio (i j : Fin 3) : Γ(ProjectiveSmoothing.totalScheme K, wholeChart K i) :=
  ProjectiveSpectrum.Proj.awayToSection (grading K) (variableClass K i)
    (Away.mk (grading K) (variableClass_degree_one K i) 1 (variableClass K j)
      (by simpa using variableClass_degree_one K j))

def restrictedRatio (i j : Fin 3) : Γ(ProjectiveSmoothing.totalScheme K, wholeOverlap K i j) :=
  (ProjectiveSmoothing.totalScheme K).presheaf.map (homOfLE inf_le_left).op
    (homogeneousRatio K i j)

def oppositeRatio (i j : Fin 3) : Γ(ProjectiveSmoothing.totalScheme K, wholeOverlap K i j) :=
  (ProjectiveSmoothing.totalScheme K).presheaf.map (homOfLE inf_le_right).op
    (homogeneousRatio K j i)

set_option maxHeartbeats 1000000 in
-- Three-chart Proj quotient-ring localization reductions exceed the default elaboration budget.
theorem restrictedRatio_mul_opposite (i j : Fin 3) :
    restrictedRatio K i j * oppositeRatio K i j = 1 := by
  apply Subtype.ext
  funext p
  apply HomogeneousLocalization.val_injective
  let : p.1.asHomogeneousIdeal.toIdeal.IsPrime := p.1.isPrime
  have hi : variableClass K i ∈ p.1.asHomogeneousIdeal.toIdeal.primeCompl := p.property.1
  have hj : variableClass K j ∈ p.1.asHomogeneousIdeal.toIdeal.primeCompl := p.property.2
  dsimp [restrictedRatio, oppositeRatio, homogeneousRatio]
  erw [Proj.mul_apply]
  rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_one]
  erw [Proj.res_apply, Proj.res_apply]
  erw [ProjectiveSpectrum.Proj.awayToSection_apply,
    ProjectiveSpectrum.Proj.awayToSection_apply]
  erw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk]
  erw [Localization.mk_eq_mk', Localization.mk_eq_mk',
    IsLocalization.map_mk', IsLocalization.map_mk']
  simp only [RingHom.id_apply]
  convert! IsLocalization.mk'_mul_mk'_eq_one
    (S := Localization p.1.asHomogeneousIdeal.toIdeal.primeCompl) ⟨_, hj⟩ ⟨_, hi⟩ using 1
  simp only [pow_one]
  rfl

def originalOverlapUnit (i j : Fin 3) :
    Γ(ProjectiveSmoothing.totalScheme K, wholeOverlap K i j)ˣ where
  val := restrictedRatio K i j
  inv := oppositeRatio K i j
  val_inv := restrictedRatio_mul_opposite K i j
  inv_val := by rw [mul_comm, restrictedRatio_mul_opposite]

abbrev familyChart (i : Fin 3) : (Family K).Opens := toTotal K ⁻¹ᵁ wholeChart K i
abbrev familyOverlap (i j : Fin 3) : (Family K).Opens := toTotal K ⁻¹ᵁ wholeOverlap K i j

theorem familyCharts_cover : (⨆ i : Fin 3, familyChart K i) = ⊤ :=
  Scheme.Hom.iSup_preimage_eq_top _ (ProjectiveSmoothing.standardCharts_cover K)

theorem familyOverlap_eq (i j : Fin 3) :
    familyOverlap K i j = familyChart K i ⊓ familyChart K j := rfl

def familyOverlapUnit (i j : Fin 3) : Γ(Family K, familyOverlap K i j)ˣ :=
  Units.map ((toTotal K).app (wholeOverlap K i j)).hom (originalOverlapUnit K i j)

def quadraticOverlapUnit (i j : Fin 3) : Γ(Family K, familyOverlap K i j)ˣ :=
  familyOverlapUnit K i j ^ 2

@[simp] theorem quadraticOverlapUnit_val (i j : Fin 3) :
    (quadraticOverlapUnit K i j).val =
      ((toTotal K).app (wholeOverlap K i j) (restrictedRatio K i j)) ^ 2 := rfl

def quadraticRestrictedUnit (i j : Fin 3) (W : (Family K).Opens)
    (hW : W ≤ familyOverlap K i j) : Γ(Family K, W)ˣ :=
  Units.map ((Family K).presheaf.map (homOfLE hW).op).hom (quadraticOverlapUnit K i j)

theorem quadraticRestrictedUnit_restrict (i j : Fin 3) (W V : (Family K).Opens)
    (hV : V ≤ W) (hW : W ≤ familyOverlap K i j) :
    Units.map ((Family K).presheaf.map (homOfLE hV).op).hom
      (quadraticRestrictedUnit K i j W hW) =
        quadraticRestrictedUnit K i j V (hV.trans hW) := by
  apply Units.ext
  change (Family K).presheaf.map (homOfLE hV).op
    ((Family K).presheaf.map (homOfLE hW).op (quadraticOverlapUnit K i j).val) = _
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

def originalQuadraticClass : ProjectiveSmoothing.CoordinateRing K :=
  variableClass K 2 * (variableClass K 0 + variableClass K 1 -
    algebraMap (ProjectiveSmoothing.Base K) (ProjectiveSmoothing.CoordinateRing K)
      (X + 1) * variableClass K 2)

theorem originalQuadraticClass_degree : originalQuadraticClass K ∈ grading K 2 := by
  have hlinear : variableClass K 0 + variableClass K 1 -
      algebraMap (ProjectiveSmoothing.Base K) (ProjectiveSmoothing.CoordinateRing K)
        (X + 1) * variableClass K 2 ∈ grading K 1 := by
    apply Submodule.sub_mem _
    · exact Submodule.add_mem _ (variableClass_degree_one K 0) (variableClass_degree_one K 1)
    · simpa only [Algebra.smul_def] using
        (grading K 1).smul_mem (X + 1) (variableClass_degree_one K 2)
  exact SetLike.mul_mem_graded (variableClass_degree_one K 2) hlinear

def originalQuadraticSection (i : Fin 3) :
    Γ(ProjectiveSmoothing.totalScheme K, wholeChart K i) :=
  ProjectiveSpectrum.Proj.awayToSection (grading K) (variableClass K i)
    (Away.mk (grading K) (variableClass_degree_one K i) 2 (originalQuadraticClass K)
      (by simpa using originalQuadraticClass_degree K))

def familyQuadraticSection (i : Fin 3) : Γ(Family K, familyChart K i) :=
  (toTotal K).app (wholeChart K i) (originalQuadraticSection K i)

theorem localization_quadratic_frame {R S : Type*} [CommRing R] [CommRing S]
    (M : Submonoid R) [Algebra R S] [IsLocalization M S] (a b : M) (q : R) :
    IsLocalization.mk' S q (a ^ 2) =
      (IsLocalization.mk' S (b : R) a) ^ 2 * IsLocalization.mk' S q (b ^ 2) := by
  symm
  apply IsLocalization.eq_mk'_iff_mul_eq.mpr
  simp only [SubmonoidClass.coe_pow, map_pow]
  calc
    (IsLocalization.mk' S (b : R) a) ^ 2 * IsLocalization.mk' S q (b ^ 2) *
        (algebraMap R S a) ^ 2 =
      (IsLocalization.mk' S (b : R) a * algebraMap R S a) ^ 2 *
        IsLocalization.mk' S q (b ^ 2) := by ring
    _ = (algebraMap R S b) ^ 2 * IsLocalization.mk' S q (b ^ 2) := by
      rw [IsLocalization.mk'_spec]
    _ = algebraMap R S q := by
      rw [← map_pow]
      exact IsLocalization.mk'_spec' S q (b ^ 2)

set_option maxHeartbeats 1500000 in
-- Three original graded fractions require explicit normalization in the actual prime localization.
theorem originalQuadraticSection_transition (i j : Fin 3) :
    (ProjectiveSmoothing.totalScheme K).presheaf.map (homOfLE inf_le_left).op
        (originalQuadraticSection K i) =
      (restrictedRatio K i j) ^ 2 *
        (ProjectiveSmoothing.totalScheme K).presheaf.map (homOfLE inf_le_right).op
          (originalQuadraticSection K j) := by
  apply Subtype.ext
  funext p
  apply HomogeneousLocalization.val_injective
  let : p.1.asHomogeneousIdeal.toIdeal.IsPrime := p.1.isPrime
  have hi : variableClass K i ∈ p.1.asHomogeneousIdeal.toIdeal.primeCompl := p.property.1
  have hj : variableClass K j ∈ p.1.asHomogeneousIdeal.toIdeal.primeCompl := p.property.2
  dsimp [restrictedRatio, homogeneousRatio, originalQuadraticSection]
  erw [Proj.mul_apply, Proj.pow_apply]
  rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow]
  erw [Proj.res_apply, Proj.res_apply, Proj.res_apply]
  erw [ProjectiveSpectrum.Proj.awayToSection_apply,
    ProjectiveSpectrum.Proj.awayToSection_apply,
    ProjectiveSpectrum.Proj.awayToSection_apply]
  erw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk,
    HomogeneousLocalization.Away.val_mk]
  simp only [Localization.mk_eq_mk', IsLocalization.map_mk', RingHom.id_apply]
  convert! localization_quadratic_frame
    (S := Localization p.1.asHomogeneousIdeal.toIdeal.primeCompl)
    p.1.asHomogeneousIdeal.toIdeal.primeCompl ⟨_, hi⟩ ⟨_, hj⟩ (originalQuadraticClass K) using 1
  simp only [pow_one]
  rfl

def wholeRatioOn (U : (ProjectiveSmoothing.totalScheme K).Opens)
    (i j : Fin 3) (hi : U ≤ wholeChart K i) : Γ(ProjectiveSmoothing.totalScheme K, U) :=
  (ProjectiveSmoothing.totalScheme K).presheaf.map (homOfLE hi).op (homogeneousRatio K i j)

theorem localization_ratio_comp {R S : Type*} [CommRing R] [CommRing S]
    (M : Submonoid R) [Algebra R S] [IsLocalization M S] (a b : M) (c : R) :
    IsLocalization.mk' S (b : R) a * IsLocalization.mk' S c b =
      IsLocalization.mk' S c a := by
  rw [← IsLocalization.mk'_mul, mul_comm (b : R) c]
  exact IsLocalization.mk'_cancel c a b

set_option maxHeartbeats 1500000 in
-- Normalize three original homogeneous fractions in their actual prime localizations.
theorem wholeRatioOn_cocycle (U : (ProjectiveSmoothing.totalScheme K).Opens)
    (i j k : Fin 3) (hi : U ≤ wholeChart K i) (hj : U ≤ wholeChart K j) :
    wholeRatioOn K U i j hi * wholeRatioOn K U j k hj = wholeRatioOn K U i k hi := by
  apply Subtype.ext
  funext p
  apply HomogeneousLocalization.val_injective
  let : p.1.asHomogeneousIdeal.toIdeal.IsPrime := p.1.isPrime
  have hpi : variableClass K i ∈ p.1.asHomogeneousIdeal.toIdeal.primeCompl := hi p.property
  have hpj : variableClass K j ∈ p.1.asHomogeneousIdeal.toIdeal.primeCompl := hj p.property
  dsimp [wholeRatioOn, homogeneousRatio]
  erw [Proj.mul_apply]
  rw [HomogeneousLocalization.val_mul]
  erw [Proj.res_apply, Proj.res_apply, Proj.res_apply]
  erw [ProjectiveSpectrum.Proj.awayToSection_apply,
    ProjectiveSpectrum.Proj.awayToSection_apply, ProjectiveSpectrum.Proj.awayToSection_apply]
  erw [Away.val_mk, Away.val_mk, Away.val_mk]
  simp only [Localization.mk_eq_mk', IsLocalization.map_mk', RingHom.id_apply]
  convert! localization_ratio_comp
    (S := Localization p.1.asHomogeneousIdeal.toIdeal.primeCompl)
    p.1.asHomogeneousIdeal.toIdeal.primeCompl ⟨_, hpi⟩ ⟨_, hpj⟩ (variableClass K k) using 1
  all_goals
    simp only [pow_one]
    rfl

def familyRatioOn (W : (Family K).Opens) (i j : Fin 3) (hi : W ≤ familyChart K i) :
    Γ(Family K, W) := (toTotal K).appLE (wholeChart K i) W hi (homogeneousRatio K i j)

theorem familyRatioOn_through (U : (ProjectiveSmoothing.totalScheme K).Opens)
    (W : (Family K).Opens) (i j : Fin 3) (hU : U ≤ wholeChart K i)
    (hW : W ≤ toTotal K ⁻¹ᵁ U) :
    (toTotal K).appLE U W hW (wholeRatioOn K U i j hU) =
      familyRatioOn K W i j (fun _ hx => hU (hW hx)) := by
  change ((ProjectiveSmoothing.totalScheme K).presheaf.map (homOfLE hU).op ≫
    (toTotal K).appLE U W hW) (homogeneousRatio K i j) = _
  rw [Scheme.Hom.map_appLE]
  rfl

theorem familyRatioOn_cocycle (W : (Family K).Opens) (i j k : Fin 3)
    (hi : W ≤ familyChart K i) (hj : W ≤ familyChart K j) :
    familyRatioOn K W i j hi * familyRatioOn K W j k hj = familyRatioOn K W i k hi := by
  have hW : W ≤ toTotal K ⁻¹ᵁ wholeOverlap K i j := fun _ hx => ⟨hi hx, hj hx⟩
  have h := congrArg ((toTotal K).appLE (wholeOverlap K i j) W hW)
    (wholeRatioOn_cocycle K (wholeOverlap K i j) i j k inf_le_left inf_le_right)
  rw [map_mul, familyRatioOn_through, familyRatioOn_through, familyRatioOn_through] at h
  exact h

theorem quadraticRestrictedUnit_val_eq (i j : Fin 3) (W : (Family K).Opens)
    (hW : W ≤ familyOverlap K i j) :
    (quadraticRestrictedUnit K i j W hW).val =
      (familyRatioOn K W i j (fun _ hx => (hW hx).1)) ^ 2 := by
  change (Family K).presheaf.map (homOfLE hW).op
    (((toTotal K).app (wholeOverlap K i j) (restrictedRatio K i j)) ^ 2) = _
  rw [map_pow]
  congr 1
  change ((ProjectiveSmoothing.totalScheme K).presheaf.map (homOfLE inf_le_left).op ≫
    (toTotal K).appLE (wholeOverlap K i j) W hW) (homogeneousRatio K i j) = _
  rw [Scheme.Hom.map_appLE]
  rfl

theorem quadraticRestrictedUnit_cocycle (W : (Family K).Opens) (i j k : Fin 3)
    (hi : W ≤ familyChart K i) (hj : W ≤ familyChart K j) (hk : W ≤ familyChart K k) :
    quadraticRestrictedUnit K i j W (fun _ hx => ⟨hi hx, hj hx⟩) *
        quadraticRestrictedUnit K j k W (fun _ hx => ⟨hj hx, hk hx⟩) =
      quadraticRestrictedUnit K i k W (fun _ hx => ⟨hi hx, hk hx⟩) := by
  apply Units.ext
  simp only [Units.val_mul, quadraticRestrictedUnit_val_eq]
  rw [← mul_pow, familyRatioOn_cocycle]

theorem quadraticRestrictedUnit_self (W : (Family K).Opens) (i : Fin 3)
    (hi : W ≤ familyChart K i) :
    quadraticRestrictedUnit K i i W (fun _ hx => ⟨hi hx, hi hx⟩) = 1 := by
  have h := quadraticRestrictedUnit_cocycle K W i i i hi hi hi
  exact mul_right_cancel (h.trans (one_mul _).symm)

abbrev cartierSections (W : (Family K).Opens) := Γ(Family K, W)

abbrev cartierRes {W V : (Family K).Opens} (h : W ≤ V) :
    cartierSections K V →+* cartierSections K W :=
  ((Family K).presheaf.map (homOfLE h).op).hom

@[simp] theorem cartierRes_self (W : (Family K).Opens) (r : cartierSections K W) :
    cartierRes K le_rfl r = r := by
  change (Family K).presheaf.map (𝟙 (op W)) r = r
  simp

@[simp] theorem cartierRes_comp {W V U : (Family K).Opens}
    (h : W ≤ V) (h' : V ≤ U) (r : cartierSections K U) :
    cartierRes K h (cartierRes K h' r) = cartierRes K (h.trans h') r := by
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

abbrev quadraticCoordinatesModule (W : (Family K).Opens) : ModuleCat (cartierSections K W) :=
  letI : ∀ i : Fin 3, Module (cartierSections K W)
      (cartierSections K (W ⊓ familyChart K i)) := fun i =>
    Module.compHom (cartierSections K (W ⊓ familyChart K i))
      (cartierRes K (inf_le_left : W ⊓ familyChart K i ≤ W))
  ModuleCat.of (cartierSections K W) (∀ i : Fin 3, cartierSections K (W ⊓ familyChart K i))

instance quadraticCoordinatesModule_module (W : (Family K).Opens) :
    Module (cartierSections K W) (quadraticCoordinatesModule K W) :=
  (quadraticCoordinatesModule K W).isModule

def quadraticMatching (W : (Family K).Opens) :
    Submodule (cartierSections K W) (quadraticCoordinatesModule K W) where
  carrier := {r | ∀ i j : Fin 3,
    cartierRes K (show W ⊓ familyOverlap K i j ≤ W ⊓ familyChart K j from
      fun _ hx => ⟨hx.1, hx.2.2⟩) (r j) =
    (quadraticRestrictedUnit K i j (W ⊓ familyOverlap K i j) inf_le_right).val *
      cartierRes K (show W ⊓ familyOverlap K i j ≤ W ⊓ familyChart K i from
        fun _ hx => ⟨hx.1, hx.2.1⟩) (r i)}
  zero_mem' := by
    intro i j
    change cartierRes K _ (0 : cartierSections K (W ⊓ familyChart K j)) =
      _ * cartierRes K _ (0 : cartierSections K (W ⊓ familyChart K i))
    simp only [map_zero, mul_zero]
  add_mem' := by
    intro r s hr hs i j
    change cartierRes K _ (r j + s j) = _ * cartierRes K _ (r i + s i)
    rw [map_add, map_add, hr i j, hs i j, mul_add]
  smul_mem' := by
    intro a r hr i j
    change cartierRes K _ (cartierRes K inf_le_left a * r j) =
      _ * cartierRes K _ (cartierRes K inf_le_left a * r i)
    simp only [map_mul, cartierRes_comp]
    rw [hr i j]
    ring

abbrev quadraticMatchingSections (W : (Family K).Opens) := quadraticMatching K W

theorem quadraticMultiplier_restrict {W V : (Family K).Opens} (h : W ≤ V) (i j : Fin 3) :
    cartierRes K (inf_le_inf h le_rfl)
        (quadraticRestrictedUnit K i j (V ⊓ familyOverlap K i j) inf_le_right).val =
      (quadraticRestrictedUnit K i j (W ⊓ familyOverlap K i j) inf_le_right).val :=
  congrArg Units.val (quadraticRestrictedUnit_restrict K i j
    (V ⊓ familyOverlap K i j) (W ⊓ familyOverlap K i j) (inf_le_inf h le_rfl) inf_le_right)

def quadraticMatchingRestrict {W V : (Family K).Opens} (h : W ≤ V)
    (r : quadraticMatchingSections K V) : quadraticMatchingSections K W :=
  ⟨fun i => cartierRes K (inf_le_inf h le_rfl) (r.val i), by
    intro i j
    have he := congrArg (cartierRes K (inf_le_inf h le_rfl)) (r.property i j)
    simp only [map_mul, cartierRes_comp] at he
    simpa only [cartierRes_comp] using he.trans (congrArg (fun c => c * cartierRes K
      (show W ⊓ familyOverlap K i j ≤ V ⊓ familyChart K i from
        fun _ hx => ⟨h hx.1, hx.2.1⟩) (r.val i))
      (quadraticMultiplier_restrict K h i j))⟩

/-- The actual three-chart matching module uses only the original squared ratio units. -/
def quadraticTwistPresheaf : PresheafOfModules (Family K).ringCatSheaf.obj where
  obj W := ModuleCat.of (cartierSections K W.unop) (quadraticMatchingSections K W.unop)
  map {W V} f := by
    let T : ModuleCat (cartierSections K W.unop) :=
      (ModuleCat.restrictScalars ((Family K).ringCatSheaf.obj.map f).hom).obj
        (ModuleCat.of (cartierSections K V.unop) (quadraticMatchingSections K V.unop))
    let : Module (cartierSections K W.unop) T := T.isModule
    exact ModuleCat.ofHom (Y := T)
      { toFun := quadraticMatchingRestrict K f.unop.le
        map_add' := by
          intro r s
          apply Subtype.ext
          funext i
          exact map_add _ _ _
        map_smul' := by
          intro a r
          apply Subtype.ext
          funext i
          change cartierRes K _ (cartierRes K inf_le_left a * r.val i) =
            cartierRes K inf_le_left (cartierRes K f.unop.le a) * _
          simp only [map_mul, cartierRes_comp]
          rfl }
  map_id W := by
    ext r
    apply Subtype.ext
    funext i
    exact cartierRes_self K _ _
  map_comp f g := by
    ext r
    apply Subtype.ext
    funext i
    exact (cartierRes_comp K _ _ _).symm

theorem cartier_inf_cover {ι : Type*} (W : ι → (Family K).Opens) (U : (Family K).Opens) :
    (iSup W) ⊓ U ≤ ⨆ i, W i ⊓ U := by
  intro x hx
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx.1
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hi, hx.2⟩

theorem cartier_glue_chart {ι : Type*} (U : (Family K).Opens) (W : ι → (Family K).Opens)
    (a : ∀ i, cartierSections K (W i ⊓ U))
    (hc : ∀ i j, cartierRes K (inf_le_inf inf_le_left le_rfl) (a i) =
      cartierRes K (inf_le_inf inf_le_right le_rfl) (a j)) :
    ∃! b : cartierSections K ((iSup W) ⊓ U),
      ∀ i, cartierRes K (inf_le_inf (le_iSup W i) le_rfl) b = a i := by
  apply (Family K).sheaf.existsUnique_gluing' (fun i => W i ⊓ U) ((iSup W) ⊓ U)
    (fun i => homOfLE (inf_le_inf (le_iSup W i) le_rfl)) (cartier_inf_cover K W U) a
  intro i j
  change cartierRes K (inf_le_left : (W i ⊓ U) ⊓ (W j ⊓ U) ≤ W i ⊓ U) (a i) =
    cartierRes K inf_le_right (a j)
  have h := congrArg (cartierRes K
    (show (W i ⊓ U) ⊓ (W j ⊓ U) ≤ (W i ⊓ W j) ⊓ U from
      fun _ hx => ⟨⟨hx.1.1, hx.2.1⟩, hx.1.2⟩)) (hc i j)
  simpa only [cartierRes_comp] using h

theorem quadraticTwistPresheaf_isSheaf :
    CategoryTheory.Presheaf.IsSheaf (Opens.grothendieckTopology (Family K))
      (quadraticTwistPresheaf K).presheaf := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing
    (quadraticTwistPresheaf K).presheaf).mpr
  intro ι W a hc
  have hcoord (l : Fin 3) (i j) :
      cartierRes K (inf_le_inf inf_le_left le_rfl) ((a i).val l) =
        cartierRes K (inf_le_inf inf_le_right le_rfl) ((a j).val l) :=
    congrArg (fun b : quadraticMatchingSections K (W i ⊓ W j) => b.val l) (hc i j)
  choose r hr hu using fun l : Fin 3 => cartier_glue_chart K (familyChart K l) W
    (fun i => (a i).val l) (hcoord l)
  have hm : r ∈ quadraticMatching K (iSup W) := by
    intro l m
    apply (Family K).sheaf.eq_of_locally_eq' (fun i => W i ⊓ familyOverlap K l m)
      ((iSup W) ⊓ familyOverlap K l m)
      (fun i => homOfLE (inf_le_inf (le_iSup W i) le_rfl))
      (cartier_inf_cover K W (familyOverlap K l m))
    intro i
    have hl := congrArg (cartierRes K
      (show W i ⊓ familyOverlap K l m ≤ W i ⊓ familyChart K l from
        fun _ hx => ⟨hx.1, hx.2.1⟩)) (hr l i)
    have hm := congrArg (cartierRes K
      (show W i ⊓ familyOverlap K l m ≤ W i ⊓ familyChart K m from
        fun _ hx => ⟨hx.1, hx.2.2⟩)) (hr m i)
    simp only [cartierRes_comp] at hl hm
    change cartierRes K _ (cartierRes K _ (r m)) =
      cartierRes K _ (_ * cartierRes K _ (r l))
    simp only [map_mul, cartierRes_comp]
    rw [hl, hm]
    exact ((a i).property l m).trans (congrArg (fun c => c * cartierRes K
      (show W i ⊓ familyOverlap K l m ≤ W i ⊓ familyChart K l from
        fun _ hx => ⟨hx.1, hx.2.1⟩) ((a i).val l))
      (quadraticMultiplier_restrict K (le_iSup W i) l m).symm)
  refine ⟨⟨r, hm⟩, ?_, ?_⟩
  · intro i
    apply Subtype.ext
    funext l
    exact hr l i
  · intro b hb
    apply Subtype.ext
    funext l
    apply hu l
    intro i
    exact congrArg (fun s : quadraticMatchingSections K (W i) => s.val l) (hb i)

/-- The independent actual three-chart quadratic twist, before comparison with any divisor ideal. -/
def negativeQuadraticTwist : (Family K).Modules where
  val := quadraticTwistPresheaf K
  isSheaf := quadraticTwistPresheaf_isSheaf K

theorem cartierRes_quadraticUnit (i j : Fin 3) (W V : (Family K).Opens)
    (h : W ≤ V) (hV : V ≤ familyOverlap K i j) :
    cartierRes K h (quadraticRestrictedUnit K i j V hV).val =
      (quadraticRestrictedUnit K i j W (h.trans hV)).val :=
  congrArg Units.val (quadraticRestrictedUnit_restrict K i j V W h hV)

def quadraticFromChart (i : Fin 3) (W : (Family K).Opens) (hi : W ≤ familyChart K i)
    (r : cartierSections K W) : quadraticMatchingSections K W :=
  ⟨fun j => (quadraticRestrictedUnit K i j (W ⊓ familyChart K j)
      (fun _ hx => ⟨hi hx.1, hx.2⟩)).val * cartierRes K inf_le_left r, by
    intro a b
    change cartierRes K _ (_ * cartierRes K _ r) =
      _ * cartierRes K _ (_ * cartierRes K _ r)
    simp only [map_mul, cartierRes_comp, cartierRes_quadraticUnit]
    have h := congrArg Units.val (quadraticRestrictedUnit_cocycle K
      (W ⊓ familyOverlap K a b) i a b
      (fun _ hx => hi hx.1) (fun _ hx => hx.2.1) (fun _ hx => hx.2.2))
    change _ = (_ : cartierSections K (W ⊓ familyOverlap K a b))
    rw [Units.val_mul] at h
    rw [← h]
    ring⟩

/-- A single actual regular coordinate, with its proved reconstruction on all three charts. -/
def quadraticLocalFrame (i : Fin 3) (W : (Family K).Opens) (hi : W ≤ familyChart K i) :
    quadraticMatchingSections K W ≃ₗ[cartierSections K W] cartierSections K W where
  toFun a := cartierRes K (le_inf le_rfl hi) (a.val i)
  invFun := quadraticFromChart K i W hi
  left_inv a := by
    apply Subtype.ext
    funext j
    have h := congrArg (cartierRes K
      (show W ⊓ familyChart K j ≤ W ⊓ familyOverlap K i j from
        fun _ hx => ⟨hx.1, hi hx.1, hx.2⟩)) (a.property i j)
    simp only [map_mul, cartierRes_comp, cartierRes_quadraticUnit, cartierRes_self] at h
    change _ * cartierRes K _ (cartierRes K _ (a.val i)) = a.val j
    simp only [cartierRes_comp]
    exact h.symm
  right_inv r := by
    change cartierRes K _ (_ * cartierRes K _ r) = r
    rw [quadraticRestrictedUnit_self K (W ⊓ familyChart K i) i inf_le_right]
    simp only [Units.val_one, one_mul, cartierRes_comp, cartierRes_self]
  map_add' a b := by
    change cartierRes K _ (a.val i + b.val i) = _
    exact map_add _ _ _
  map_smul' r a := by
    change cartierRes K _ (cartierRes K inf_le_left r * a.val i) = r * _
    simp only [map_mul, cartierRes_comp, cartierRes_self]

theorem quadraticLocalFrame_restrict (i : Fin 3) {W V : (Family K).Opens}
    (h : W ≤ V) (hi : V ≤ familyChart K i) (a : quadraticMatchingSections K V) :
    quadraticLocalFrame K i W (h.trans hi) (quadraticMatchingRestrict K h a) =
      cartierRes K h (quadraticLocalFrame K i V hi a) := by
  change cartierRes K _ (cartierRes K _ (a.val i)) =
    cartierRes K h (cartierRes K _ (a.val i))
  simp only [cartierRes_comp]

def quadraticLocalSheafIso (i : Fin 3) :
    (negativeQuadraticTwist K).over (familyChart K i) ≅
      SheafOfModules.unit ((Family K).ringCatSheaf.over (familyChart K i)) :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun W =>
      (quadraticLocalFrame K i W.unop.left W.unop.hom.le).toModuleIso) (by
        intro W V f
        ext a
        exact quadraticLocalFrame_restrict K i f.unop.left.le W.unop.hom.le a))

def quadraticLocalFreeOneIso (i : Fin 3) :
    SheafOfModules.free (R := (Family K).ringCatSheaf.over (familyChart K i)) PUnit ≅
      (negativeQuadraticTwist K).over (familyChart K i) :=
  coproductUniqueIso (fun _ : PUnit =>
    SheafOfModules.unit ((Family K).ringCatSheaf.over (familyChart K i))) ≪≫
      (quadraticLocalSheafIso K i).symm

def quadraticLocalGenerators : SheafOfModules.LocalGeneratorsData (negativeQuadraticTwist K) where
  I := Fin 3
  X := familyChart K
  coversTop := by
    rw [Opens.coversTop_iff]
    exact familyCharts_cover K
  generators i := (SheafOfModules.free.generatingSections PUnit).ofEpi
    (quadraticLocalFreeOneIso K i).hom

theorem negativeQuadraticTwist_locallyFree : (negativeQuadraticTwist K).IsLocallyFree := by
  let q := quadraticLocalGenerators K
  have : q.IsLocallyFreeData := by
    constructor
    intro i
    change IsIso (((SheafOfModules.free.generatingSections PUnit).ofEpi
      (quadraticLocalFreeOneIso K i).hom).π)
    rw [SheafOfModules.GeneratingSections.ofEpi_π, SheafOfModules.free.generatingSections_π]
    erw [Category.id_comp]
    exact (quadraticLocalFreeOneIso K i).isIso_hom
  exact q.isLocallyFree

def originalRatioAway (i j : Fin 3) : ProjectiveZeroFiber.FamilyChartRing K i :=
  Away.mk (grading K) (variableClass_degree_one K i) 1 (variableClass K j)
    (by simpa using variableClass_degree_one K j)

def originalQuadraticAway (i : Fin 3) : ProjectiveZeroFiber.FamilyChartRing K i :=
  Away.mk (grading K) (variableClass_degree_one K i) 2 (originalQuadraticClass K)
    (by simpa using originalQuadraticClass_degree K)

theorem localization_quadratic_polynomial {R S : Type*} [CommRing R] [CommRing S]
    (M : Submonoid R) [Algebra R S] [IsLocalization M S] (a : M) (x y z c : R) :
    IsLocalization.mk' S (z * (x + y - c * z)) (a ^ 2) =
      IsLocalization.mk' S z a * (IsLocalization.mk' S x a + IsLocalization.mk' S y a -
        algebraMap R S c * IsLocalization.mk' S z a) := by
  symm
  apply IsLocalization.eq_mk'_iff_mul_eq.mpr
  simp only [SubmonoidClass.coe_pow, map_pow]
  calc
    _ = (IsLocalization.mk' S z a * algebraMap R S a) *
        (IsLocalization.mk' S x a * algebraMap R S a +
          IsLocalization.mk' S y a * algebraMap R S a -
            algebraMap R S c * (IsLocalization.mk' S z a * algebraMap R S a)) := by ring
    _ = algebraMap R S z * (algebraMap R S x + algebraMap R S y -
        algebraMap R S c * algebraMap R S z) := by rw [IsLocalization.mk'_spec,
          IsLocalization.mk'_spec, IsLocalization.mk'_spec]
    _ = _ := by simp only [map_mul, map_sub, map_add]

set_option maxHeartbeats 1000000 in
-- Normalize the original degree-two numerator in its actual degree-zero chart localization.
theorem originalQuadraticAway_formula (i : Fin 3) :
    originalQuadraticAway K i = originalRatioAway K i 2 *
      (originalRatioAway K i 0 + originalRatioAway K i 1 -
        ProjectiveZeroFiber.familyChartGround K i (X + 1) * originalRatioAway K i 2) := by
  apply HomogeneousLocalization.val_injective
  simp only [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_sub,
    HomogeneousLocalization.val_add, originalQuadraticAway, originalRatioAway, Away.val_mk]
  change Localization.mk (originalQuadraticClass K) ⟨variableClass K i ^ 2, _⟩ =
    Localization.mk (variableClass K 2) ⟨variableClass K i ^ 1, _⟩ *
      (Localization.mk (variableClass K 0) ⟨variableClass K i ^ 1, _⟩ +
        Localization.mk (variableClass K 1) ⟨variableClass K i ^ 1, _⟩ -
          Localization.mk
            (algebraMap (ProjectiveSmoothing.Base K) (ProjectiveSmoothing.CoordinateRing K)
              (X + 1)) 1 * Localization.mk (variableClass K 2) ⟨variableClass K i ^ 1, _⟩)
  simp only [Localization.mk_eq_mk', IsLocalization.mk'_one]
  convert! localization_quadratic_polynomial
    (Submonoid.powers (variableClass K i))
    (⟨variableClass K i, Submonoid.mem_powers _⟩ : Submonoid.powers (variableClass K i))
    (variableClass K 0) (variableClass K 1) (variableClass K 2)
    (algebraMap (ProjectiveSmoothing.Base K) (ProjectiveSmoothing.CoordinateRing K) (X + 1)) using 1
  all_goals
    simp only [pow_one]

theorem originalQuadraticAway_infinity (b : Bool) :
    ProjectiveZeroFiber.familyInfinityEquiv K b
      (originalQuadraticAway K (ProjectiveNodeComponents.activeIndex b)) =
        infinityNumerator (X : Polynomial K) := by
  have h := congrArg (ProjectiveZeroFiber.familyInfinityEquiv K b)
    (originalQuadraticAway_formula K (ProjectiveNodeComponents.activeIndex b))
  change _ = ProjectiveZeroFiber.familyInfinityEquiv K b
    (ProjectiveZeroFiber.familyInfinityCoordinate K b 2 *
      (ProjectiveZeroFiber.familyInfinityCoordinate K b 0 +
        ProjectiveZeroFiber.familyInfinityCoordinate K b 1 -
          ProjectiveZeroFiber.familyChartGround K (ProjectiveNodeComponents.activeIndex b)
            (X + 1) * ProjectiveZeroFiber.familyInfinityCoordinate K b 2)) at h
  rw [map_mul, map_sub, map_add, map_mul, ProjectiveZeroFiber.familyInfinityEquiv_ground] at h
  simp only [ProjectiveMarkedSmoothing.familyInfinityEquiv_coordinate, map_add, map_one] at h
  exact h.trans (infinity_chart_numerator K b)

theorem originalRatioAway_self (i : Fin 3) : originalRatioAway K i i = 1 := by
  apply HomogeneousLocalization.val_injective
  simp only [originalRatioAway, Away.val_mk, pow_one, HomogeneousLocalization.val_one]
  rw [Localization.mk_eq_mk']
  exact IsLocalization.mk'_self _ _

theorem originalQuadraticAway_Z :
    ProjectiveSmoothing.chartAffineEquiv K (originalQuadraticAway K 2) = zNumerator K := by
  have h := congrArg (ProjectiveSmoothing.chartAffineEquiv K) (originalQuadraticAway_formula K 2)
  rw [originalRatioAway_self, one_mul, map_sub, map_add, map_mul, map_one, mul_one] at h
  have hg : ProjectiveSmoothing.chartAffineEquiv K
      (ProjectiveZeroFiber.familyChartGround K 2 (X + 1)) =
        NodeSmoothing.parameterMap K (X + 1) :=
    ProjectiveSmoothing.chartToAffine_ground K (X + 1)
  change _ = ProjectiveSmoothing.chartAffineEquiv K (ProjectiveSmoothing.chartCoordinate K 0) +
    ProjectiveSmoothing.chartAffineEquiv K (ProjectiveSmoothing.chartCoordinate K 1) - _ at h
  rw [ProjectiveSmoothing.chartAffineEquiv_x, ProjectiveSmoothing.chartAffineEquiv_y, hg,
    map_add, map_one] at h
  exact h.trans (by dsimp [zNumerator]; ring)

def originalAwayChart (i : Fin 3) :
    Spec (CommRingCat.of (ProjectiveZeroFiber.FamilyChartRing K i)) ⟶ totalScheme K :=
  AlgebraicGeometry.Proj.awayι (grading K) (variableClass K i)
    (variableClass_degree_one K i) Nat.zero_lt_one

instance originalAwayChart_open (i : Fin 3) : IsOpenImmersion (originalAwayChart K i) := by
  dsimp only [originalAwayChart]
  infer_instance

theorem originalAwayChart_range (i : Fin 3) :
    (originalAwayChart K i).opensRange = wholeChart K i :=
  AlgebraicGeometry.Proj.opensRange_awayι _ _ _ _

theorem originalAwayChart_full (i : Fin 3) :
    ⊤ ≤ originalAwayChart K i ⁻¹ᵁ wholeChart K i := by
  intro x _
  have h : originalAwayChart K i x ∈ (originalAwayChart K i).opensRange := ⟨x, rfl⟩
  rw [originalAwayChart_range] at h
  exact h

theorem scheme_appLE_congr {S T : Scheme} (f g : S ⟶ T) (e : f = g)
    (U : T.Opens) (V : S.Opens) (h : V ≤ f ⁻¹ᵁ U) (h' : V ≤ g ⁻¹ᵁ U) :
    f.appLE U V h = g.appLE U V h' := by
  subst g
  rfl

theorem scheme_appLE_top {S T : Scheme} (f : S ⟶ T) : f.appLE ⊤ ⊤ le_top = f.appTop := by
  change f.appTop ≫ S.presheaf.map (𝟙 (op ⊤)) = f.appTop
  rw [CategoryTheory.Functor.map_id, Category.comp_id]

theorem scheme_appLE_preimage {S T : Scheme} (f : S ⟶ T) (U : T.Opens) :
    f.appLE U (f ⁻¹ᵁ U) le_rfl = f.app U := by
  change f.app U ≫ S.presheaf.map (𝟙 (op (f ⁻¹ᵁ U))) = f.app U
  rw [CategoryTheory.Functor.map_id, Category.comp_id]

theorem originalAwayChart_app (i : Fin 3) :
    ProjectiveSpectrum.Proj.awayToSection (grading K) (variableClass K i) ≫
        (originalAwayChart K i).appLE (wholeChart K i) ⊤ (originalAwayChart_full K i) =
      (Scheme.ΓSpecIso (CommRingCat.of (ProjectiveZeroFiber.FamilyChartRing K i))).inv := by
  let U := wholeChart K i
  let e := AlgebraicGeometry.Proj.basicOpenIsoSpec (grading K) (variableClass K i)
    (variableClass_degree_one K i) Nat.zero_lt_one
  have he : e.hom ≫ originalAwayChart K i = U.ι := by
    change e.hom ≫ e.inv ≫ U.ι = U.ι
    rw [Iso.hom_inv_id_assoc]
  have hU : ⊤ ≤ U.ι ⁻¹ᵁ U := fun x _ => x.property
  have hcomp : (originalAwayChart K i).appLE U ⊤ (originalAwayChart_full K i) ≫
      e.hom.appTop = U.topIso.inv := by
    have h := Scheme.Hom.appLE_comp_appLE e.hom (originalAwayChart K i) U ⊤ ⊤
      (originalAwayChart_full K i) le_top
    have hc : ⊤ ≤ (e.hom ≫ originalAwayChart K i) ⁻¹ᵁ U := by
      rw [he]
      exact hU
    have h' := scheme_appLE_congr _ _ he U ⊤ hc hU
    have hh : U.ι.appLE U ⊤ hU = U.topIso.inv := by
      simp only [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
      rfl
    rw [scheme_appLE_top] at h
    exact h.trans (h'.trans hh)
  have happ := AlgebraicGeometry.Proj.basicOpenToSpec_app_top (grading K) (variableClass K i)
  change e.hom.appTop =
    (Scheme.ΓSpecIso (CommRingCat.of (ProjectiveZeroFiber.FamilyChartRing K i))).hom ≫
      ProjectiveSpectrum.Proj.awayToSection (grading K) (variableClass K i) ≫ U.topIso.inv at happ
  apply (cancel_mono e.hom.appTop).mp
  rw [Category.assoc, hcomp, happ, Iso.inv_hom_id_assoc]

theorem originalQuadraticSection_app (i : Fin 3) :
    (originalAwayChart K i).appLE (wholeChart K i) ⊤ (originalAwayChart_full K i)
        (originalQuadraticSection K i) =
      (Scheme.ΓSpecIso (CommRingCat.of (ProjectiveZeroFiber.FamilyChartRing K i))).inv
        (originalQuadraticAway K i) :=
  ConcreteCategory.congr_hom (originalAwayChart_app K i) (originalQuadraticAway K i)

theorem originalQuadraticSection_spec_pull (i : Fin 3) (S : CommRingCat.{u})
    (a : CommRingCat.of (ProjectiveZeroFiber.FamilyChartRing K i) ⟶ S)
    (h : ⊤ ≤ (Spec.map a ≫ originalAwayChart K i) ⁻¹ᵁ wholeChart K i) :
    (Spec.map a ≫ originalAwayChart K i).appLE (wholeChart K i) ⊤ h
        (originalQuadraticSection K i) =
      (Scheme.ΓSpecIso S).inv (a.hom (originalQuadraticAway K i)) := by
  have hc : (originalAwayChart K i).appLE (wholeChart K i) ⊤ (originalAwayChart_full K i) ≫
      (Spec.map a).appTop =
        (Spec.map a ≫ originalAwayChart K i).appLE (wholeChart K i) ⊤ h := by
    have hcomp := Scheme.Hom.appLE_comp_appLE (Spec.map a) (originalAwayChart K i)
      (wholeChart K i) ⊤ ⊤ (originalAwayChart_full K i) le_top
    rw [scheme_appLE_top] at hcomp
    exact hcomp
  calc
    _ = (Spec.map a).appTop ((originalAwayChart K i).appLE (wholeChart K i) ⊤
        (originalAwayChart_full K i) (originalQuadraticSection K i)) :=
      (ConcreteCategory.congr_hom hc (originalQuadraticSection K i)).symm
    _ = (Spec.map a).appTop
        ((Scheme.ΓSpecIso (CommRingCat.of (ProjectiveZeroFiber.FamilyChartRing K i))).inv
          (originalQuadraticAway K i)) := by rw [originalQuadraticSection_app]
    _ = _ := (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality a)
      (originalQuadraticAway K i)).symm

theorem familyQuadraticSection_spec_pull (i : Fin 3) (S : CommRingCat.{u})
    (f : Spec S ⟶ Family K)
    (a : CommRingCat.of (ProjectiveZeroFiber.FamilyChartRing K i) ⟶ S)
    (hf : f ≫ toTotal K = Spec.map a ≫ originalAwayChart K i)
    (h : ⊤ ≤ f ⁻¹ᵁ familyChart K i) :
    f.appLE (familyChart K i) ⊤ h (familyQuadraticSection K i) =
      (Scheme.ΓSpecIso S).inv (a.hom (originalQuadraticAway K i)) := by
  have ht : ⊤ ≤ (f ≫ toTotal K) ⁻¹ᵁ wholeChart K i := h
  have hm : ⊤ ≤ (Spec.map a ≫ originalAwayChart K i) ⁻¹ᵁ wholeChart K i := by
    rw [← hf]
    exact ht
  have hc : (toTotal K).app (wholeChart K i) ≫ f.appLE (familyChart K i) ⊤ h =
      (f ≫ toTotal K).appLE (wholeChart K i) ⊤ ht := by
    have hcomp := Scheme.Hom.appLE_comp_appLE f (toTotal K)
      (wholeChart K i) (familyChart K i) ⊤ le_rfl h
    rw [scheme_appLE_preimage] at hcomp
    exact hcomp
  calc
    _ = (f ≫ toTotal K).appLE (wholeChart K i) ⊤ ht (originalQuadraticSection K i) :=
      ConcreteCategory.congr_hom hc (originalQuadraticSection K i)
    _ = (Spec.map a ≫ originalAwayChart K i).appLE (wholeChart K i) ⊤ hm
        (originalQuadraticSection K i) :=
      ConcreteCategory.congr_hom (scheme_appLE_congr _ _ hf _ _ ht hm)
        (originalQuadraticSection K i)
    _ = _ := originalQuadraticSection_spec_pull K i S a hm

theorem markedInfinityChart_full (b : Bool) :
    ⊤ ≤ markedPolynomialChart K b ⁻¹ᵁ familyChart K (ProjectiveNodeComponents.activeIndex b) := by
  intro x _
  have h : markedPolynomialChart K b x ∈ (markedPolynomialChart K b).opensRange := ⟨x, rfl⟩
  rw [markedPolynomialChart_range] at h
  exact h

theorem markedZChart_full : ⊤ ≤ markedZChart K ⁻¹ᵁ familyChart K 2 := by
  intro x _
  have h : markedZChart K x ∈ (markedZChart K).opensRange := ⟨x, rfl⟩
  rw [markedZChart_range] at h
  exact h

theorem familyQuadraticSection_infinity (b : Bool) :
    (markedPolynomialChart K b).appLE (familyChart K (ProjectiveNodeComponents.activeIndex b))
        ⊤ (markedInfinityChart_full K b)
        (familyQuadraticSection K (ProjectiveNodeComponents.activeIndex b)) =
      markedInfinityEquation K := by
  let a := CommRingCat.ofHom
    ((Polynomial.mapRingHom (algebraMap (Polynomial K) (markedBaseRing K))).comp
      (ProjectiveZeroFiber.familyInfinityEquiv K b).toRingHom)
  have hf : markedPolynomialChart K b ≫ toTotal K =
      Spec.map a ≫ originalAwayChart K (ProjectiveNodeComponents.activeIndex b) := by
    rw [markedPolynomialChart_total]
    change Spec.map (CommRingCat.ofHom
      (Polynomial.mapRingHom (algebraMap (Polynomial K) (markedBaseRing K)))) ≫
        (Spec.map (CommRingCat.ofHom (ProjectiveZeroFiber.familyInfinityEquiv K b).toRingHom) ≫
          originalAwayChart K (ProjectiveNodeComponents.activeIndex b)) = _
    rw [← Category.assoc, ← Spec.map_comp]
    rfl
  calc
    _ = (Scheme.ΓSpecIso (CommRingCat.of (Polynomial (markedBaseRing K)))).inv
        (a.hom (originalQuadraticAway K (ProjectiveNodeComponents.activeIndex b))) :=
      familyQuadraticSection_spec_pull K _ _ _ a hf (markedInfinityChart_full K b)
    _ = _ := by
      change (Scheme.ΓSpecIso (CommRingCat.of (Polynomial (markedBaseRing K)))).inv
        ((Polynomial.mapRingHom (algebraMap (Polynomial K) (markedBaseRing K)))
          (ProjectiveZeroFiber.familyInfinityEquiv K b
            (originalQuadraticAway K (ProjectiveNodeComponents.activeIndex b)))) = _
      rw [originalQuadraticAway_infinity]
      apply congrArg
      change (infinityNumerator (X : Polynomial K)).map
        (algebraMap (Polynomial K) (markedBaseRing K)) = _
      exact infinityNumerator_map _ _

theorem familyQuadraticSection_Z :
    (markedZChart K).appLE (familyChart K 2) ⊤ (markedZChart_full K)
        (familyQuadraticSection K 2) = markedZEquation K := by
  let a := CommRingCat.ofHom ((algebraMap (Polynomial (Polynomial K)) (markedZRing K)).comp
    (ProjectiveSmoothing.chartAffineEquiv K).toRingHom)
  have hf : markedZChart K ≫ toTotal K = Spec.map a ≫ originalAwayChart K 2 := by
    rw [markedZChart_total]
    change Spec.map (CommRingCat.ofHom (algebraMap (Polynomial (Polynomial K)) (markedZRing K))) ≫
      (Spec.map (CommRingCat.ofHom (ProjectiveSmoothing.chartAffineEquiv K).toRingHom) ≫
        originalAwayChart K 2) = _
    rw [← Category.assoc, ← Spec.map_comp]
    rfl
  calc
    _ = (Scheme.ΓSpecIso (CommRingCat.of (markedZRing K))).inv
        (a.hom (originalQuadraticAway K 2)) :=
      familyQuadraticSection_spec_pull K 2 _ _ a hf (markedZChart_full K)
    _ = _ := by
      change (Scheme.ΓSpecIso (CommRingCat.of (markedZRing K))).inv
        (algebraMap (Polynomial (Polynomial K)) (markedZRing K)
          (ProjectiveSmoothing.chartAffineEquiv K (originalQuadraticAway K 2))) = _
      rw [originalQuadraticAway_Z]
      rfl

def nativeRing (i : Fin 3) : CommRingCat.{u} :=
  ![CommRingCat.of (Polynomial (markedBaseRing K)),
    CommRingCat.of (Polynomial (markedBaseRing K)), CommRingCat.of (markedZRing K)] i

def nativeChart (i : Fin 3) : Spec (nativeRing K i) ⟶ Family K := by
  refine Fin.cases ?_ ?_ i
  · exact markedPolynomialChart K false
  · intro j
    refine Fin.cases ?_ ?_ j
    · exact markedPolynomialChart K true
    · intro k
      refine Fin.cases ?_ ?_ k
      · exact markedZChart K
      · intro n
        exact n.elim0

instance nativeChart_open (i : Fin 3) : IsOpenImmersion (nativeChart K i) := by
  fin_cases i
  · exact markedPolynomialChart_open K false
  · exact markedPolynomialChart_open K true
  · exact markedZChart_open K

theorem nativeChart_range (i : Fin 3) : (nativeChart K i).opensRange = familyChart K i := by
  fin_cases i
  · exact markedPolynomialChart_range K false
  · exact markedPolynomialChart_range K true
  · exact markedZChart_range K

theorem nativeChart_full (i : Fin 3) : ⊤ ≤ nativeChart K i ⁻¹ᵁ familyChart K i := by
  intro x _
  have h : nativeChart K i x ∈ (nativeChart K i).opensRange := ⟨x, rfl⟩
  rw [nativeChart_range] at h
  exact h

def nativeEquation (i : Fin 3) : Γ(Spec (nativeRing K i), ⊤) := by
  refine Fin.cases ?_ ?_ i
  · exact markedInfinityEquation K
  · intro j
    refine Fin.cases ?_ ?_ j
    · exact markedInfinityEquation K
    · intro k
      refine Fin.cases ?_ ?_ k
      · exact markedZEquation K
      · intro n
        exact n.elim0

theorem nativeEquation_regular (i : Fin 3) : IsRegular (nativeEquation K i) := by
  fin_cases i
  · exact markedInfinityEquation_regular K
  · exact markedInfinityEquation_regular K
  · exact markedZEquation_regular K

set_option maxHeartbeats 1000000 in
-- Normalize the three dependent native chart section-ring types against their proved equations.
theorem nativeEquation_principal (i : Fin 3) :
    ((markedIdealData K).comap (nativeChart K i)).ideal
        ⟨⊤, isAffineOpen_top (Spec (nativeRing K i))⟩ = Ideal.span {nativeEquation K i} := by
  fin_cases i
  · exact markedIdealData_infinity_top K false
  · exact markedIdealData_infinity_top K true
  · exact markedIdealData_Z_top K

theorem nativeEquation_pull (i : Fin 3) :
    (nativeChart K i).appLE (familyChart K i) ⊤ (nativeChart_full K i)
      (familyQuadraticSection K i) = nativeEquation K i := by
  fin_cases i
  · exact familyQuadraticSection_infinity K false
  · exact familyQuadraticSection_infinity K true
  · exact familyQuadraticSection_Z K

def nativeKernelIso (i : Fin 3) :
    SheafOfModules.unit (Spec (nativeRing K i)).ringCatSheaf ≅
      chartMarkedIdeal K (nativeChart K i) := by
  refine Fin.cases ?_ ?_ i
  · exact markedInfinityKernelIso K false
  · intro j
    refine Fin.cases ?_ ?_ j
    · exact markedInfinityKernelIso K true
    · intro k
      refine Fin.cases ?_ ?_ k
      · exact markedZKernelIso K
      · intro n
        exact n.elim0

def familyAffineChart (i : Fin 3) : (Family K).affineOpens :=
  ⟨familyChart K i, by
    rw [← nativeChart_range]
    exact isAffineOpen_opensRange (nativeChart K i)⟩

def nativeImageAffine (i : Fin 3) : (Family K).affineOpens :=
  ⟨nativeChart K i ''ᵁ ⊤,
    (isAffineOpen_top (Spec (nativeRing K i))).image_of_isOpenImmersion (nativeChart K i)⟩

def nativeSectionsIso (i : Fin 3) :
    Γ(Family K, familyChart K i) ≅ Γ(Spec (nativeRing K i), ⊤) :=
  (Family K).presheaf.mapIso
    (eqToIso ((nativeChart K i).image_top_eq_opensRange.trans (nativeChart_range K i))).op ≪≫
      (nativeChart K i).appIso ⊤

theorem nativeSectionsIso_hom (i : Fin 3) :
    (nativeSectionsIso K i).hom =
      (nativeChart K i).appLE (familyChart K i) ⊤ (nativeChart_full K i) := by
  rw [nativeSectionsIso, Iso.trans_hom, CategoryTheory.Functor.mapIso_hom, Iso.op_hom,
    eqToIso.hom, Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE]

theorem nativeSectionsIso_equation (i : Fin 3) :
    (nativeSectionsIso K i).hom (familyQuadraticSection K i) = nativeEquation K i := by
  rw [nativeSectionsIso_hom]
  exact nativeEquation_pull K i

theorem markedIdeal_transport_comap (U V : (Family K).affineOpens) (e : U.1 = V.1) :
    ((markedIdealData K).ideal V).comap
        ((Family K).presheaf.map (eqToHom e.symm).op).hom =
      (markedIdealData K).ideal U := by
  have h : U = V := Subtype.ext e
  subst V
  change ((markedIdealData K).ideal U).comap
    ((Family K).presheaf.map (𝟙 (op U.1))).hom = _
  rw [CategoryTheory.Functor.map_id]
  rfl

theorem nativeIdeal_comap (i : Fin 3) :
    ((markedIdealData K).ideal (familyAffineChart K i)).comap (nativeSectionsIso K i).inv.hom =
      ((markedIdealData K).comap (nativeChart K i)).ideal
        ⟨⊤, isAffineOpen_top (Spec (nativeRing K i))⟩ := by
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, nativeSectionsIso, Iso.trans_inv,
    CategoryTheory.Functor.mapIso_inv, Iso.op_inv, eqToIso.inv]
  change ((markedIdealData K).ideal (familyAffineChart K i)).comap
    (((Family K).presheaf.map (eqToHom
      (((nativeChart K i).image_top_eq_opensRange.trans (nativeChart_range K i)).symm)).op).hom.comp
        ((nativeChart K i).appIso ⊤).inv.hom) = _
  rw [← Ideal.comap_comap]
  exact congrArg (fun J => J.comap ((nativeChart K i).appIso ⊤).inv.hom)
    (markedIdeal_transport_comap K (nativeImageAffine K i) (familyAffineChart K i)
      ((nativeChart K i).image_top_eq_opensRange.trans (nativeChart_range K i)))

theorem familyQuadraticSection_regular (i : Fin 3) : IsRegular (familyQuadraticSection K i) := by
  apply regular_of_injective (nativeSectionsIso K i).hom.hom
    (ConcreteCategory.bijective_of_isIso _).1
  rw [nativeSectionsIso_equation]
  exact nativeEquation_regular K i

/-- Principalness on the original open, reflected through its actual chart ring Iso. -/
theorem familyQuadraticSection_principal (i : Fin 3) :
    (markedIdealData K).ideal (familyAffineChart K i) =
      Ideal.span {familyQuadraticSection K i} := by
  apply Ideal.comap_injective_of_surjective (nativeSectionsIso K i).inv.hom
    (ConcreteCategory.bijective_of_isIso _).2
  rw [nativeIdeal_comap, nativeEquation_principal]
  have h := span_comap_equiv (nativeSectionsIso K i).symm.commRingCatIsoToRingEquiv
    (familyQuadraticSection K i)
  change (Ideal.span {familyQuadraticSection K i}).comap (nativeSectionsIso K i).inv.hom =
    Ideal.span {(nativeSectionsIso K i).hom (familyQuadraticSection K i)} at h
  rw [nativeSectionsIso_equation] at h
  exact h.symm


abbrev markedSections (W : (Family K).Opens) := Γ(markedIdealSheaf K, W)

abbrev markedRes {W V : (Family K).Opens} (h : W ≤ V) :
    markedSections K V →+ markedSections K W :=
  ((markedIdealSheaf K).presheaf.map (homOfLE h).op).hom

@[simp] theorem markedRes_self (W : (Family K).Opens) (s : markedSections K W) :
    markedRes K le_rfl s = s := by
  change (markedIdealSheaf K).presheaf.map (𝟙 (op W)) s = s
  simp

@[simp] theorem markedRes_comp {W V U : (Family K).Opens}
    (h : W ≤ V) (h' : V ≤ U) (s : markedSections K U) :
    markedRes K h (markedRes K h' s) = markedRes K (h.trans h') s := by
  rw [← AddCommGrpCat.comp_apply, ← Functor.map_comp]
  rfl

theorem markedInclusion_injective (W : (Family K).Opens) :
    Function.Injective ((markedIdealInclusion K).app W) :=
  (ModuleCat.mono_iff_injective
    ((familySections K W).map (markedIdealInclusion K))).mp inferInstance

theorem markedInclusion_res {W V : (Family K).Opens} (h : W ≤ V)
    (s : markedSections K V) :
    (markedIdealInclusion K).app W (markedRes K h s) =
      cartierRes K h ((markedIdealInclusion K).app V s) :=
  ConcreteCategory.congr_hom (markedIdealInclusion_restrict K h) s

theorem familyKernelGenerator_exists (i : Fin 3) :
    ∃ s : markedSections K (familyChart K i),
      (markedIdealInclusion K).app (familyChart K i) s = familyQuadraticSection K i := by
  apply (Set.ext_iff.mp (markedIdealInclusion_range K (familyAffineChart K i)) _).mpr
  change familyQuadraticSection K i ∈ (markedIdealData K).ideal (familyAffineChart K i)
  rw [familyQuadraticSection_principal]
  exact Ideal.subset_span (Set.mem_singleton _)

def familyKernelGenerator (i : Fin 3) : markedSections K (familyChart K i) :=
  (familyKernelGenerator_exists K i).choose

@[simp] theorem familyKernelGenerator_inclusion (i : Fin 3) :
    (markedIdealInclusion K).app (familyChart K i) (familyKernelGenerator K i) =
      familyQuadraticSection K i := (familyKernelGenerator_exists K i).choose_spec

theorem familySection_through (U : (totalScheme K).Opens) (W : (Family K).Opens)
    (i : Fin 3) (hU : U ≤ wholeChart K i) (hW : W ≤ toTotal K ⁻¹ᵁ U)
    (s : Γ(totalScheme K, wholeChart K i)) :
    (toTotal K).appLE U W hW
        ((totalScheme K).presheaf.map (homOfLE hU).op s) =
      cartierRes K (fun _ hx => hU (hW hx)) ((toTotal K).app (wholeChart K i) s) := by
  change ((totalScheme K).presheaf.map (homOfLE hU).op ≫
    (toTotal K).appLE U W hW) s = _
  rw [Scheme.Hom.map_appLE]
  rfl

theorem familyQuadraticSection_transition (i j : Fin 3) (W : (Family K).Opens)
    (hW : W ≤ familyOverlap K i j) :
    cartierRes K (fun _ hx => (hW hx).1) (familyQuadraticSection K i) =
      (quadraticRestrictedUnit K i j W hW).val *
        cartierRes K (fun _ hx => (hW hx).2) (familyQuadraticSection K j) := by
  have h := congrArg ((toTotal K).appLE (wholeOverlap K i j) W hW)
    (originalQuadraticSection_transition K i j)
  rw [map_mul, map_pow, familySection_through, familySection_through] at h
  change _ = ((toTotal K).appLE (wholeOverlap K i j) W hW
    (wholeRatioOn K (wholeOverlap K i j) i j inf_le_left)) ^ 2 * _ at h
  rw [familyRatioOn_through] at h
  rw [quadraticRestrictedUnit_val_eq]
  exact h

def localMatchingKernel (W : (Family K).Opens) (r : quadraticMatchingSections K W)
    (i : Fin 3) : markedSections K (W ⊓ familyChart K i) :=
  r.val i • markedRes K inf_le_right (familyKernelGenerator K i)

theorem localMatchingKernel_inclusion (W : (Family K).Opens)
    (r : quadraticMatchingSections K W) (i : Fin 3) :
    (markedIdealInclusion K).app (W ⊓ familyChart K i) (localMatchingKernel K W r i) =
      r.val i * cartierRes K inf_le_right (familyQuadraticSection K i) := by
  rw [localMatchingKernel, Scheme.Modules.Hom.app_smul, markedInclusion_res,
    familyKernelGenerator_inclusion]
  rfl

theorem localMatchingKernel_compatible (W : (Family K).Opens)
    (r : quadraticMatchingSections K W) (i j : Fin 3) :
    markedRes K (inf_le_left :
      (W ⊓ familyChart K i) ⊓ (W ⊓ familyChart K j) ≤ W ⊓ familyChart K i)
        (localMatchingKernel K W r i) =
      markedRes K inf_le_right (localMatchingKernel K W r j) := by
  apply markedInclusion_injective
  rw [markedInclusion_res, markedInclusion_res,
    localMatchingKernel_inclusion, localMatchingKernel_inclusion]
  simp only [map_mul, cartierRes_comp]
  let V := (W ⊓ familyChart K i) ⊓ (W ⊓ familyChart K j)
  have hv : V ≤ W ⊓ familyOverlap K i j := fun _ hx => ⟨hx.1.1, hx.1.2, hx.2.2⟩
  have h := congrArg (cartierRes K hv) (r.property i j)
  simp only [map_mul, cartierRes_comp, cartierRes_quadraticUnit] at h
  rw [h, familyQuadraticSection_transition K i j V (hv.trans inf_le_right)]
  ac_rfl

theorem familyChart_inf_cover (W : (Family K).Opens) :
    W ≤ ⨆ i : Fin 3, W ⊓ familyChart K i := by
  intro x hx
  have hxt : x ∈ (⨆ i : Fin 3, familyChart K i) := by
    rw [familyCharts_cover]
    trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hxt
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hx, hi⟩

def markedKernelAsSheaf : TopCat.Sheaf AddCommGrpCat (Family K) :=
  (SheafOfModules.toSheaf (Family K).ringCatSheaf).obj (markedIdealSheaf K)

theorem matchingKernel_exists (W : (Family K).Opens) (r : quadraticMatchingSections K W) :
    ∃! s : markedSections K W, ∀ i : Fin 3,
      markedRes K inf_le_left s = localMatchingKernel K W r i := by
  exact (markedKernelAsSheaf K).existsUnique_gluing'
    (fun i : Fin 3 => W ⊓ familyChart K i) W (fun _ => homOfLE inf_le_left)
    (familyChart_inf_cover K W) (localMatchingKernel K W r)
    (localMatchingKernel_compatible K W r)

def matchingToKernelSection (W : (Family K).Opens) (r : quadraticMatchingSections K W) :
    markedSections K W := (matchingKernel_exists K W r).choose

theorem matchingToKernelSection_res (W : (Family K).Opens)
    (r : quadraticMatchingSections K W) (i : Fin 3) :
    markedRes K inf_le_left (matchingToKernelSection K W r) = localMatchingKernel K W r i :=
  (matchingKernel_exists K W r).choose_spec.1 i

theorem markedSections_ext (W : (Family K).Opens) (s t : markedSections K W)
    (h : ∀ i : Fin 3, markedRes K (inf_le_left : W ⊓ familyChart K i ≤ W) s =
      markedRes K inf_le_left t) : s = t :=
  (markedKernelAsSheaf K).eq_of_locally_eq'
    (fun i : Fin 3 => W ⊓ familyChart K i) W (fun _ => homOfLE inf_le_left)
    (familyChart_inf_cover K W) s t h

theorem markedRes_smul {W V : (Family K).Opens} (h : W ≤ V)
    (a : cartierSections K V) (s : markedSections K V) :
    markedRes K h (a • s) = cartierRes K h a • markedRes K h s :=
  Scheme.Modules.map_smul _ _ _ _

theorem matchingToKernelSection_add (W : (Family K).Opens)
    (r s : quadraticMatchingSections K W) :
    matchingToKernelSection K W (r + s) =
      matchingToKernelSection K W r + matchingToKernelSection K W s := by
  apply markedSections_ext K W
  intro i
  simp only [map_add, matchingToKernelSection_res]
  change (r.val i + s.val i) • _ = r.val i • _ + s.val i • _
  exact add_smul _ _ _

theorem matchingToKernelSection_smul (W : (Family K).Opens)
    (a : cartierSections K W) (r : quadraticMatchingSections K W) :
    matchingToKernelSection K W (a • r) = a • matchingToKernelSection K W r := by
  apply markedSections_ext K W
  intro i
  rw [markedRes_smul, matchingToKernelSection_res, matchingToKernelSection_res]
  change (cartierRes K inf_le_left a * r.val i) • _ =
    cartierRes K inf_le_left a • (r.val i • _)
  exact mul_smul _ _ _

theorem localMatchingKernel_restrict {W V : (Family K).Opens} (h : W ≤ V)
    (r : quadraticMatchingSections K V) (i : Fin 3) :
    localMatchingKernel K W (quadraticMatchingRestrict K h r) i =
      markedRes K (inf_le_inf h le_rfl) (localMatchingKernel K V r i) := by
  apply markedInclusion_injective
  rw [markedInclusion_res, localMatchingKernel_inclusion, localMatchingKernel_inclusion]
  simp only [map_mul, cartierRes_comp]
  rfl

theorem matchingToKernelSection_restrict {W V : (Family K).Opens} (h : W ≤ V)
    (r : quadraticMatchingSections K V) :
    matchingToKernelSection K W (quadraticMatchingRestrict K h r) =
      markedRes K h (matchingToKernelSection K V r) := by
  apply markedSections_ext K W
  intro i
  rw [matchingToKernelSection_res, localMatchingKernel_restrict]
  have he := congrArg (markedRes K (inf_le_inf h le_rfl))
    (matchingToKernelSection_res K V r i)
  simp only [markedRes_comp] at he ⊢
  exact he.symm

/-- Gluing the actual local multiplication maps into the same original categorical kernel. -/
def negativeTwistToMarkedKernel : negativeQuadraticTwist K ⟶ markedIdealSheaf K where
  val :=
    { app := fun W => ModuleCat.ofHom
        { toFun := matchingToKernelSection K W.unop
          map_add' := matchingToKernelSection_add K W.unop
          map_smul' := matchingToKernelSection_smul K W.unop }
      naturality := by
        intro W V f
        ext r
        exact matchingToKernelSection_restrict K f.unop.le r }

theorem negativeTwistToMarkedKernel_local (W : (Family K).Opens)
    (r : quadraticMatchingSections K W) (i : Fin 3) (hi : W ≤ familyChart K i) :
    (negativeTwistToMarkedKernel K).app W r =
      quadraticLocalFrame K i W hi r •
        markedRes K hi (familyKernelGenerator K i) := by
  have h := congrArg (markedRes K (le_inf le_rfl hi)) (matchingToKernelSection_res K W r i)
  simp only [localMatchingKernel, markedRes_smul, markedRes_comp, markedRes_self] at h
  exact h

/-- The three actual affine-chart basic-open families form a basis on the original family. -/
def familyCartierBasis (p : Σ i : Fin 3, cartierSections K (familyChart K i)) :
    (Family K).Opens := (Family K).basicOpen p.2

theorem familyCartierBasis_isBasis :
    TopologicalSpace.Opens.IsBasis (Set.range (familyCartierBasis K)) := by
  rw [TopologicalSpace.Opens.isBasis_iff_nbhd]
  intro W x hx
  have hxt : x ∈ (⨆ i : Fin 3, familyChart K i) := by
    rw [familyCharts_cover]
    trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hxt
  obtain ⟨f, hf, hxf⟩ := (familyAffineChart K i).prop.exists_basicOpen_le ⟨x, hx⟩ hi
  exact ⟨familyCartierBasis K ⟨i, f⟩, ⟨⟨i, f⟩, rfl⟩, hxf, hf⟩

theorem familyScalar_basicOpen_bijective (i : Fin 3)
    (f : cartierSections K (familyChart K i)) :
    Function.Bijective (fun a : cartierSections K ((Family K).basicOpen f) =>
      a • markedRes K ((Family K).basicOpen_le f) (familyKernelGenerator K i)) := by
  let W := (Family K).basicOpen f
  have := (familyAffineChart K i).prop.isLocalization_basicOpen f
  have hr : IsRegular (cartierRes K ((Family K).basicOpen_le f)
      (familyQuadraticSection K i)) := by
    have h := (IsSMulRegular.of_isLocalization (cartierSections K W)
      (Submonoid.powers f) (familyQuadraticSection_regular K i).left.isSMulRegular).isLeftRegular
    exact ⟨h, h.right_of_commute (fun _ => Commute.all _ _)⟩
  have hincl (a : cartierSections K W) :
      (markedIdealInclusion K).app W
          (a • markedRes K ((Family K).basicOpen_le f) (familyKernelGenerator K i)) =
        a * cartierRes K ((Family K).basicOpen_le f) (familyQuadraticSection K i) := by
    rw [Scheme.Modules.Hom.app_smul, markedInclusion_res, familyKernelGenerator_inclusion]
    rfl
  constructor
  · intro a b h
    apply hr.right
    have he := congrArg ((markedIdealInclusion K).app W) h
    rw [hincl, hincl] at he
    exact he
  · intro s
    let a : cartierSections K W := (markedIdealInclusion K).app W s
    have hs : a ∈ (markedIdealData K).ideal
        ((Family K).affineBasicOpen (U := familyAffineChart K i) f) := by
      exact (Set.ext_iff.mp (markedIdealInclusion_range K
        ((Family K).affineBasicOpen (U := familyAffineChart K i) f)) a).mp ⟨s, rfl⟩
    rw [← Scheme.IdealSheafData.map_ideal_basicOpen _ (familyAffineChart K i) f,
      familyQuadraticSection_principal, Ideal.map_span, Set.image_singleton] at hs
    obtain ⟨r, he⟩ : ∃ r : cartierSections K W,
        a = cartierRes K ((Family K).basicOpen_le f) (familyQuadraticSection K i) * r :=
      Ideal.mem_span_singleton.mp hs
    refine ⟨r, markedInclusion_injective K W ?_⟩
    rw [hincl]
    change _ = a
    rw [he, mul_comm]

theorem negativeTwistToMarkedKernel_basicOpen_bijective
    (p : Σ i : Fin 3, cartierSections K (familyChart K i)) :
    Function.Bijective ((negativeTwistToMarkedKernel K).app (familyCartierBasis K p)) := by
  rcases p with ⟨i, f⟩
  have he : (fun r : quadraticMatchingSections K ((Family K).basicOpen f) =>
      (negativeTwistToMarkedKernel K).app (familyCartierBasis K ⟨i, f⟩) r) =
      (fun a : cartierSections K ((Family K).basicOpen f) =>
        a • markedRes K ((Family K).basicOpen_le f) (familyKernelGenerator K i)) ∘
          quadraticLocalFrame K i ((Family K).basicOpen f) ((Family K).basicOpen_le f) := by
    funext r
    exact negativeTwistToMarkedKernel_local K _ r i ((Family K).basicOpen_le f)
  change Function.Bijective (fun r : quadraticMatchingSections K ((Family K).basicOpen f) =>
    (negativeTwistToMarkedKernel K).app (familyCartierBasis K ⟨i, f⟩) r)
  rw [he]
  exact (familyScalar_basicOpen_bijective K i f).comp (LinearEquiv.bijective _)

theorem negativeTwistToMarkedKernel_isIso : IsIso (negativeTwistToMarkedKernel K) := by
  apply (isIso_iff_of_reflects_iso _ (Scheme.Modules.toPresheaf (Family K))).mp
  have h : IsIso ((SheafOfModules.toSheaf (Family K).ringCatSheaf).map
      (negativeTwistToMarkedKernel K)) := by
    apply TopCat.Sheaf.isIso_iff_isIso_basis (familyCartierBasis_isBasis K)
    intro p
    exact (ConcreteCategory.isIso_iff_bijective _).mpr
      (negativeTwistToMarkedKernel_basicOpen_bijective K p)
  change IsIso ((sheafToPresheaf (Opens.grothendieckTopology
    (Family K)) AddCommGrpCat).map
      ((SheafOfModules.toSheaf (Family K).ringCatSheaf).map (negativeTwistToMarkedKernel K)))
  infer_instance

/-- The actual evaluation kernel of all four original marks is the original three-chart O(-2). -/
def markedIdealNegativeQuadraticIso : markedIdealSheaf K ≅ negativeQuadraticTwist K := by
  let := negativeTwistToMarkedKernel_isIso K
  exact (asIso (negativeTwistToMarkedKernel K)).symm



/-! Field-specialized equations are checked in the actual hyperbola quotient, not a domain model. -/

abbrev scalarZx (c : K) : Hyperbola.CoordinateRing K c :=
  Ideal.Quotient.mk (Hyperbola.equationIdeal K c) (NodeAlgebra.innerX K)

abbrev scalarZy (c : K) : Hyperbola.CoordinateRing K c :=
  Ideal.Quotient.mk (Hyperbola.equationIdeal K c) (NodeAlgebra.outerY K)

def pairEvaluation (a b : K) : Polynomial (Polynomial K) →+* K :=
  (Polynomial.evalRingHom a).comp (Polynomial.evalRingHom (C b))

theorem pairEvaluation_kernel (a b : K) :
    RingHom.ker (pairEvaluation K a b) =
      Ideal.span {C (X - C a), X - C (C b)} := by
  let e := Polynomial.quotientSpanCXSubCXSubCAlgEquiv (x := a) (y := C b)
  have he : pairEvaluation K a b = e.toRingHom.comp (Ideal.Quotient.mk _) := rfl
  rw [he, RingHom.ker_comp_of_injective _ e.injective, Ideal.mk_ker]

def scalarMovingEvaluation (c : K) (b : Bool) : Hyperbola.CoordinateRing K c →+* K :=
  Ideal.Quotient.lift (Hyperbola.equationIdeal K c)
    (pairEvaluation K (if b then 1 else c) (if b then c else 1)) (by
      change Hyperbola.equationIdeal K c ≤ RingHom.ker (pairEvaluation K _ _)
      rw [Hyperbola.equationIdeal, Ideal.span_le]
      rintro p (rfl : p = _)
      change pairEvaluation K _ _ (Hyperbola.equation K c) = 0
      cases b <;> simp [pairEvaluation, Hyperbola.equation, NodeAlgebra.innerX,
        NodeAlgebra.outerY])

theorem scalarMovingEvaluation_original (c : K) (b : Bool) :
    (scalarMovingEvaluation K c b).comp (Ideal.Quotient.mk _) =
      (Polynomial.evalRingHom c).comp (movingPlaneMap K b).toRingHom := by
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext'
    · apply RingHom.ext
      intro a
      cases b <;> simp [scalarMovingEvaluation, pairEvaluation, movingPlaneMap]
    · cases b <;> simp [scalarMovingEvaluation, pairEvaluation, movingPlaneMap]
  · cases b <;> simp [scalarMovingEvaluation, pairEvaluation, movingPlaneMap]

@[simp] theorem scalarMovingEvaluation_x (c : K) (b : Bool) :
    scalarMovingEvaluation K c b (scalarZx K c) = if b then 1 else c := by
  cases b <;> simp [scalarMovingEvaluation, scalarZx, pairEvaluation, NodeAlgebra.innerX]

@[simp] theorem scalarMovingEvaluation_y (c : K) (b : Bool) :
    scalarMovingEvaluation K c b (scalarZy K c) = if b then c else 1 := by
  cases b <;> simp [scalarMovingEvaluation, scalarZy, pairEvaluation, NodeAlgebra.outerY]

@[simp] theorem scalarMovingEvaluation_constant (c : K) (b : Bool) (a : K) :
    scalarMovingEvaluation K c b (algebraMap K (Hyperbola.CoordinateRing K c) a) = a := by
  change scalarMovingEvaluation K c b
    (Ideal.Quotient.mk (Hyperbola.equationIdeal K c) (C (C a))) = a
  cases b <;> simp [scalarMovingEvaluation, pairEvaluation]

theorem scalarZx_sub_parameter (c : K) :
    scalarZx K c - algebraMap K (Hyperbola.CoordinateRing K c) c =
      -(scalarZx K c) * (scalarZy K c - 1) := by
  have h := Hyperbola.coordinate_relation K c
  change scalarZx K c * scalarZy K c = _ at h
  linear_combination h

theorem scalarZy_sub_parameter (c : K) :
    scalarZy K c - algebraMap K (Hyperbola.CoordinateRing K c) c =
      -(scalarZy K c) * (scalarZx K c - 1) := by
  have h := Hyperbola.coordinate_relation K c
  change scalarZx K c * scalarZy K c = _ at h
  linear_combination h

theorem scalarMovingEvaluation_false_kernel (c : K) :
    RingHom.ker (scalarMovingEvaluation K c false) = Ideal.span {scalarZy K c - 1} := by
  rw [scalarMovingEvaluation, Ideal.ker_quotient_lift, pairEvaluation_kernel,
    Ideal.map_span]
  simp only [Bool.false_eq_true, ↓reduceIte, Set.image_insert_eq, Set.image_singleton,
    map_sub, map_one]
  change Ideal.span {scalarZx K c - algebraMap K _ c, scalarZy K c - 1} = _
  apply le_antisymm
  · rw [Ideal.span_le]
    intro p hp
    rcases hp with (rfl | rfl)
    · rw [scalarZx_sub_parameter]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
    · exact Ideal.subset_span (Set.mem_singleton _)
  · exact Ideal.span_mono (by intro p hp; exact Set.mem_insert_of_mem _ hp)

theorem scalarMovingEvaluation_true_kernel (c : K) :
    RingHom.ker (scalarMovingEvaluation K c true) = Ideal.span {scalarZx K c - 1} := by
  rw [scalarMovingEvaluation, Ideal.ker_quotient_lift, pairEvaluation_kernel,
    Ideal.map_span]
  simp only [↓reduceIte, Set.image_insert_eq, Set.image_singleton, map_sub, map_one]
  change Ideal.span {scalarZx K c - 1, scalarZy K c - algebraMap K _ c} = _
  apply le_antisymm
  · rw [Ideal.span_le]
    intro p hp
    rcases hp with (rfl | rfl)
    · exact Ideal.subset_span (Set.mem_singleton _)
    · rw [scalarZy_sub_parameter]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
  · exact Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))

theorem scalarZNumerator_factor (c : K) :
    scalarZNumerator K c = -(scalarZx K c - 1) * (scalarZy K c - 1) := by
  have h := Hyperbola.coordinate_relation K c
  change scalarZx K c * scalarZy K c = _ at h
  have he : scalarZNumerator K c = scalarZx K c + scalarZy K c -
      algebraMap K (Hyperbola.CoordinateRing K c) (c + 1) := by
    rw [scalarZNumerator, map_sub, map_add]
    rfl
  rw [he, map_add, map_one]
  linear_combination h

theorem scalarZ_coprime (c : K) (hc : c ≠ 1) :
    IsCoprime (scalarZx K c - 1) (scalarZy K c - 1) := by
  let u : (Hyperbola.CoordinateRing K c)ˣ :=
    Units.map (algebraMap K (Hyperbola.CoordinateRing K c))
      (Units.mk0 (c - 1) (sub_ne_zero.mpr hc))
  have hu : (u : Hyperbola.CoordinateRing K c) = algebraMap K _ c - 1 := by
    change (algebraMap K _) (c - 1) = _
    rw [map_sub, map_one]
  refine ⟨(↑u⁻¹ : Hyperbola.CoordinateRing K c) * scalarZy K c, ↑u⁻¹, ?_⟩
  have he : scalarZy K c * (scalarZx K c - 1) + (scalarZy K c - 1) = u := by
    rw [hu]
    have h := Hyperbola.coordinate_relation K c
    change scalarZx K c * scalarZy K c = _ at h
    linear_combination h
  calc
    _ = (↑u⁻¹ : Hyperbola.CoordinateRing K c) *
        (scalarZy K c * (scalarZx K c - 1) + (scalarZy K c - 1)) := by ring
    _ = 1 := by rw [he, Units.inv_mul]

/-- The joint kernel in every actual scalar Z chart, including c=0, with c=1 precisely excluded. -/
theorem scalarZ_joint_kernel (c : K) (hc : c ≠ 1) :
    RingHom.ker (scalarMovingEvaluation K c false) ⊓
        RingHom.ker (scalarMovingEvaluation K c true) = Ideal.span {scalarZNumerator K c} := by
  rw [scalarMovingEvaluation_false_kernel, scalarMovingEvaluation_true_kernel,
    ← Ideal.mul_eq_inf_of_isCoprime
      ((Ideal.isCoprime_span_singleton_iff _ _).mpr (scalarZ_coprime K c hc).symm),
    Ideal.span_singleton_mul_span_singleton, scalarZNumerator_factor,
    neg_mul, Ideal.span_singleton_neg, mul_comm]

/-- The actual specialized Z-chart evaluation kernel, not a new fibre model. -/
def scalarZKernelEquiv (c : K) (hc : c ≠ 1) :
    Hyperbola.CoordinateRing K c ≃ₗ[Hyperbola.CoordinateRing K c]
    (RingHom.ker (scalarMovingEvaluation K c false) ⊓
      RingHom.ker (scalarMovingEvaluation K c true) : Ideal (Hyperbola.CoordinateRing K c)) :=
  regularPrincipalEquiv _ (scalarZNumerator_regular K c) ≪≫ₗ
    LinearEquiv.ofEq _ _ (scalarZ_joint_kernel K c hc).symm

@[simp] theorem scalarZKernelEquiv_apply (c : K) (hc : c ≠ 1)
    (r : Hyperbola.CoordinateRing K c) :
    (scalarZKernelEquiv K c hc r : Hyperbola.CoordinateRing K c) = r * scalarZNumerator K c := rfl

section PrincipalSpecialization
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- Actual scalar extension of a principal ideal, using regularity checked on BOTH sides. -/
def regularPrincipalBaseChangeEquiv (q : R) (hq : IsRegular q)
    (hs : IsRegular (algebraMap R S q)) :
    S ⊗[R] (Ideal.span {q} : Ideal R) ≃ₗ[S]
      (Ideal.span {algebraMap R S q} : Ideal S) :=
  TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl S S)
      (regularPrincipalEquiv q hq).symm ≪≫ₗ
    TensorProduct.AlgebraTensorModule.rid R S S ≪≫ₗ
      regularPrincipalEquiv (algebraMap R S q) hs

@[simp] theorem regularPrincipalBaseChangeEquiv_tmul (q : R) (hq : IsRegular q)
    (hs : IsRegular (algebraMap R S q)) (a : S) (v : Ideal.span {q}) :
    (regularPrincipalBaseChangeEquiv q hq hs (a ⊗ₜ[R] v) : S) =
      a * algebraMap R S (v : R) := by
  have hv := congrArg (fun z : Ideal.span {q} => (z : R))
    ((regularPrincipalEquiv q hq).apply_symm_apply v)
  rw [regularPrincipalEquiv_apply] at hv
  simp only [regularPrincipalBaseChangeEquiv, LinearEquiv.trans_apply,
    TensorProduct.AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply,
    TensorProduct.AlgebraTensorModule.rid_tmul, regularPrincipalEquiv_apply]
  rw [Algebra.smul_def, ← hv, map_mul]
  ring

end PrincipalSpecialization

section ActualFieldSpecialization
variable (L : Type u) [Field L] (ρ : Polynomial K →+* L)
    (hc : GeneralFieldFibre.scalarValue K L ρ ≠ 1)

def markedFieldMap : markedBaseRing K →+* L :=
  IsLocalization.Away.lift (X - 1 : Polynomial K)
    (show IsUnit (ρ (X - 1)) by
      rw [map_sub, map_one]
      exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hc))

@[simp] theorem markedFieldMap_algebraMap (p : Polynomial K) :
    markedFieldMap K L ρ hc (algebraMap (Polynomial K) (markedBaseRing K) p) = ρ p :=
  IsLocalization.Away.lift_eq _ _ p

@[simp] theorem markedFieldMap_parameter :
    markedFieldMap K L ρ hc (markedParameter K) = GeneralFieldFibre.scalarValue K L ρ :=
  markedFieldMap_algebraMap K L ρ hc X

def markedFieldZMap : markedZRing K →+* GeneralFieldFibre.AffineQuotient K L ρ :=
  IsLocalization.Away.lift (NodeSmoothing.parameterMap K X - 1)
    (show IsUnit (GeneralFieldFibre.affineQuotientMap K L ρ
      (NodeSmoothing.parameterMap K X - 1)) from by
      have h : GeneralFieldFibre.affineQuotientMap K L ρ (NodeSmoothing.parameterMap K X) =
          algebraMap L (GeneralFieldFibre.AffineQuotient K L ρ)
            (GeneralFieldFibre.scalarValue K L ρ) := by
        rw [NodeSmoothing.parameterMap_X, map_mul,
          GeneralFieldFibre.affineQuotientMap_inner, GeneralFieldFibre.affineQuotientMap_outer]
        exact Hyperbola.coordinate_relation L _
      rw [map_sub, map_one, h, ← map_one (algebraMap L _), ← map_sub]
      exact (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hc)).map (algebraMap L _))

@[simp] theorem markedFieldZMap_algebraMap (p : Polynomial (Polynomial K)) :
    markedFieldZMap K L ρ hc (algebraMap _ (markedZRing K) p) =
      GeneralFieldFibre.affineQuotientMap K L ρ p := IsLocalization.Away.lift_eq _ _ p

theorem markedFieldZMap_numerator :
    markedFieldZMap K L ρ hc (algebraMap _ (markedZRing K) (zNumerator K)) =
      scalarZNumerator L (GeneralFieldFibre.scalarValue K L ρ) := by
  rw [markedFieldZMap_algebraMap, zNumerator_factor, map_mul, map_neg, map_sub, map_sub,
    map_one, GeneralFieldFibre.affineQuotientMap_inner,
    GeneralFieldFibre.affineQuotientMap_outer, scalarZNumerator_factor]

/-- The infinity-chart equation specializes through the unchanged original coefficient map. -/
theorem markedFieldInfinityMap_numerator :
    Polynomial.mapRingHom (markedFieldMap K L ρ hc)
      (infinityNumerator (markedParameter K)) =
        infinityNumerator (GeneralFieldFibre.scalarValue K L ρ) := by
  rw [Polynomial.coe_mapRingHom, infinityNumerator_map, markedFieldMap_parameter]

end ActualFieldSpecialization

section FieldChartCompatibility
variable (L : Type u) [Field L] (ρ : Polynomial K →+* L)
    (hc : GeneralFieldFibre.scalarValue K L ρ ≠ 1)

@[reassoc] theorem toMarkedFamily_total :
    GeneralMarkedFibre.toMarkedFamily K L ρ hc ≫ toTotal K =
      GeneralFieldFibre.toTotal K L ρ := by
  rw [GeneralMarkedFibre.toMarkedFamily, Category.assoc]
  change (GeneralMarkedFibre.restrictedFibreIso K L ρ hc).inv ≫
    GeneralMarkedFibre.restrictedToTotal K L ρ hc = _
  rw [← GeneralMarkedFibre.restrictedFibreIso_total, Iso.inv_hom_id_assoc]

@[reassoc] theorem markedFieldZMap_original :
    GeneralFieldFibre.quotientChart K L ρ ≫ GeneralMarkedFibre.toMarkedFamily K L ρ hc =
      Spec.map (CommRingCat.ofHom (markedFieldZMap K L ρ hc)) ≫ markedZChart K := by
  apply (cancel_mono (toTotal K)).mp
  rw [Category.assoc, toMarkedFamily_total, GeneralFieldFibre.quotientChart_total,
    Category.assoc, markedZChart_total, ← Category.assoc, ← Spec.map_comp]
  congr 2
  exact (congrArg CommRingCat.ofHom (RingHom.ext (markedFieldZMap_algebraMap K L ρ hc))).symm

@[reassoc] theorem markedFieldInfinityMap_original (b : Bool) :
    GeneralFieldFibre.polynomialChart K L ρ b ≫
        GeneralMarkedFibre.toMarkedFamily K L ρ hc =
      Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (markedFieldMap K L ρ hc))) ≫
        markedPolynomialChart K b := by
  apply (cancel_mono (toTotal K)).mp
  rw [Category.assoc, toMarkedFamily_total, GeneralFieldFibre.polynomialChart_total,
    Category.assoc, markedPolynomialChart_total, ← Category.assoc, ← Spec.map_comp]
  congr 2
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext
    intro p
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
      GeneralFieldFibre.coefficientEvaluation, Polynomial.coe_mapRingHom,
      Polynomial.map_C, markedFieldMap_algebraMap]
  · simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
      GeneralFieldFibre.coefficientEvaluation, Polynomial.coe_mapRingHom, Polynomial.map_X]

/-- The scalar evaluation maps are precisely the original arbitrary-coefficient moving points. -/
theorem fieldMovingEvaluation_original (b : Bool) :
    (scalarMovingEvaluation L (GeneralFieldFibre.scalarValue K L ρ) b).comp
      (GeneralFieldFibre.affineQuotientMap K L ρ) =
        ρ.comp (movingPlaneMap K b).toRingHom := by
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext'
    · apply RingHom.ext
      intro a
      change scalarMovingEvaluation L _ b
        (GeneralFieldFibre.affineQuotientMap K L ρ (C (C a))) = _
      rw [GeneralFieldFibre.affineQuotientMap_constant]
      rw [scalarMovingEvaluation_constant]
      simp [movingPlaneMap, GeneralFieldFibre.groundMap]
    · change scalarMovingEvaluation L _ b
        (GeneralFieldFibre.affineQuotientMap K L ρ (NodeAlgebra.innerX K)) = _
      rw [GeneralFieldFibre.affineQuotientMap_inner, scalarMovingEvaluation_x]
      cases b <;> simp [movingPlaneMap, GeneralFieldFibre.scalarValue]
  · change scalarMovingEvaluation L _ b
      (GeneralFieldFibre.affineQuotientMap K L ρ (NodeAlgebra.outerY K)) = _
    rw [GeneralFieldFibre.affineQuotientMap_outer, scalarMovingEvaluation_y]
    cases b <;> simp [movingPlaneMap, GeneralFieldFibre.scalarValue]

@[reassoc] theorem fieldMovingEvaluation_chart (b : Bool) :
    Spec.map (CommRingCat.ofHom
      (scalarMovingEvaluation L (GeneralFieldFibre.scalarValue K L ρ) b)) ≫
        GeneralFieldFibre.quotientChart K L ρ =
      GeneralMarkedFibre.fieldMark K L ρ (if b then 3 else 2) := by
  apply pullback.hom_ext
  · change _ ≫ GeneralFieldFibre.toTotal K L ρ = _ ≫ GeneralFieldFibre.toTotal K L ρ
    rw [Category.assoc, GeneralFieldFibre.quotientChart_total,
      ← Category.assoc, ← Spec.map_comp, GeneralMarkedFibre.fieldMark_total]
    change Spec.map (CommRingCat.ofHom
      ((scalarMovingEvaluation L (GeneralFieldFibre.scalarValue K L ρ) b).comp
        (GeneralFieldFibre.affineQuotientMap K L ρ))) ≫ _ = _
    rw [fieldMovingEvaluation_original]
    change Spec.map (CommRingCat.ofHom (movingPlaneMap K b).toRingHom ≫
      CommRingCat.ofHom ρ) ≫ _ = _
    rw [Spec.map_comp, Category.assoc]
    cases b <;> rfl
  · change _ ≫ GeneralFieldFibre.structureMorphism K L ρ =
      _ ≫ GeneralFieldFibre.structureMorphism K L ρ
    rw [Category.assoc, GeneralFieldFibre.quotientChart_ground, ← Spec.map_comp,
      GeneralMarkedFibre.fieldMark_ground]
    change Spec.map (CommRingCat.ofHom
      ((scalarMovingEvaluation L (GeneralFieldFibre.scalarValue K L ρ) b).comp
        (algebraMap L (GeneralFieldFibre.AffineQuotient K L ρ)))) = 𝟙 _
    convert Spec.map_id (CommRingCat.of L) using 1
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact scalarMovingEvaluation_constant L _ b a

end FieldChartCompatibility

section KernelSpecialization
variable (L : Type u) [Field L] (ρ : Polynomial K →+* L)
    (hc : GeneralFieldFibre.scalarValue K L ρ ≠ 1)

@[reassoc] theorem markedFieldMap_original :
    Spec.map (CommRingCat.ofHom (markedFieldMap K L ρ hc)) ≫ (markedBaseIso K).inv =
      GeneralMarkedFibre.openPoint K L ρ hc := by
  let : Mono (baseEmbedding K) := by
    change Mono (baseOpen K).ι
    infer_instance
  apply (cancel_mono (baseEmbedding K)).mp
  rw [Category.assoc, markedBaseIso_inv_base, ← Spec.map_comp,
    GeneralMarkedFibre.openPoint_embedding]
  congr 1
  apply CommRingCat.hom_ext
  exact RingHom.ext (markedFieldMap_algebraMap K L ρ hc)

theorem markedFieldZMap_isPullback :
    IsPullback (Spec.map (CommRingCat.ofHom (markedFieldZMap K L ρ hc)))
      (GeneralFieldFibre.quotientChart K L ρ) (markedZChart K)
      (GeneralMarkedFibre.toMarkedFamily K L ρ hc) := by
  apply IsOpenImmersion.isPullback
  · exact markedFieldZMap_original K L ρ hc
  · rw [markedZChart_range, ← Scheme.Hom.comp_preimage, toMarkedFamily_total,
      GeneralFieldFibre.quotientChart_range]
    rfl

theorem markedFieldInfinityMap_isPullback (b : Bool) :
    IsPullback
      (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (markedFieldMap K L ρ hc))))
      (GeneralFieldFibre.polynomialChart K L ρ b) (markedPolynomialChart K b)
      (GeneralMarkedFibre.toMarkedFamily K L ρ hc) := by
  apply IsOpenImmersion.isPullback
  · exact markedFieldInfinityMap_original K L ρ hc b
  · rw [markedPolynomialChart_range, ← Scheme.Hom.comp_preimage, toMarkedFamily_total,
      GeneralFieldFibre.polynomialChart_range]
    rfl

def scalarInfinityKernelEquiv (c : L) (hc : c ≠ 1) : Polynomial L ≃ₗ[Polynomial L]
    (RingHom.ker (evalRingHom (0 : L)) ⊓ RingHom.ker (evalRingHom (1 : L)) ⊓
      RingHom.ker (reciprocalEvaluation c) : Ideal (Polynomial L)) :=
  regularPrincipalEquiv _ (infinityNumerator_regular c) ≪≫ₗ
    LinearEquiv.ofEq _ _ (infinity_joint_kernel c (isUnit_iff_ne_zero.mpr
      (sub_ne_zero.mpr hc))).symm

/-- The actual infinity kernel extends by the actual original field-chart map. -/
def markedInfinityKernelSpecializationIso :
    letI : Algebra (Polynomial (markedBaseRing K)) (Polynomial L) :=
      (Polynomial.mapRingHom (markedFieldMap K L ρ hc)).toAlgebra
    (Polynomial L ⊗[Polynomial (markedBaseRing K)]
      (RingHom.ker (evalRingHom (0 : markedBaseRing K)) ⊓
        RingHom.ker (evalRingHom (1 : markedBaseRing K)) ⊓
          RingHom.ker (reciprocalEvaluation (markedParameter K)) :
            Ideal (Polynomial (markedBaseRing K)))) ≃ₗ[Polynomial L]
      (RingHom.ker (evalRingHom (0 : L)) ⊓ RingHom.ker (evalRingHom (1 : L)) ⊓
        RingHom.ker (reciprocalEvaluation (GeneralFieldFibre.scalarValue K L ρ)) :
          Ideal (Polynomial L)) :=
  letI : Algebra (Polynomial (markedBaseRing K)) (Polynomial L) :=
    (Polynomial.mapRingHom (markedFieldMap K L ρ hc)).toAlgebra
  TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl (Polynomial L) (Polynomial L))
      (markedInfinityKernelEquiv K).symm ≪≫ₗ
    TensorProduct.AlgebraTensorModule.rid (Polynomial (markedBaseRing K))
      (Polynomial L) (Polynomial L) ≪≫ₗ
      scalarInfinityKernelEquiv L (GeneralFieldFibre.scalarValue K L ρ) hc

/-- The actual nodal/smooth Z kernel extends by the actual original field-chart map. -/
def markedZKernelSpecializationIso :
    letI : Algebra (markedZRing K) (GeneralFieldFibre.AffineQuotient K L ρ) :=
      (markedFieldZMap K L ρ hc).toAlgebra
    (GeneralFieldFibre.AffineQuotient K L ρ ⊗[markedZRing K]
      (RingHom.ker (markedMovingMap K false) ⊓ RingHom.ker (markedMovingMap K true) :
        Ideal (markedZRing K))) ≃ₗ[GeneralFieldFibre.AffineQuotient K L ρ]
      (RingHom.ker (scalarMovingEvaluation L (GeneralFieldFibre.scalarValue K L ρ) false) ⊓
        RingHom.ker (scalarMovingEvaluation L (GeneralFieldFibre.scalarValue K L ρ) true) :
          Ideal (GeneralFieldFibre.AffineQuotient K L ρ)) :=
  letI : Algebra (markedZRing K) (GeneralFieldFibre.AffineQuotient K L ρ) :=
    (markedFieldZMap K L ρ hc).toAlgebra
  TensorProduct.AlgebraTensorModule.congr
      (LinearEquiv.refl (GeneralFieldFibre.AffineQuotient K L ρ)
        (GeneralFieldFibre.AffineQuotient K L ρ)) (markedZKernelEquiv K).symm ≪≫ₗ
    TensorProduct.AlgebraTensorModule.rid (markedZRing K)
      (GeneralFieldFibre.AffineQuotient K L ρ) (GeneralFieldFibre.AffineQuotient K L ρ) ≪≫ₗ
        scalarZKernelEquiv L (GeneralFieldFibre.scalarValue K L ρ) hc

end KernelSpecialization

section FieldImageIdeal
variable (L : Type u) [Field L] (ρ : Polynomial K →+* L)
    (hc : GeneralFieldFibre.scalarValue K L ρ ≠ 1)

theorem toMarkedFamily_isPullback :
    IsPullback (GeneralMarkedFibre.toMarkedFamily K L ρ hc)
      (GeneralFieldFibre.structureMorphism K L ρ) (ProjectiveMarkedSmoothing.structureMorphism K)
      (GeneralMarkedFibre.openPoint K L ρ hc) := by
  apply (IsPullback.of_hasPullback (ProjectiveMarkedSmoothing.structureMorphism K)
    (GeneralMarkedFibre.openPoint K L ρ hc)).of_iso
    (GeneralMarkedFibre.restrictedFibreIso K L ρ hc) (Iso.refl _) (Iso.refl _) (Iso.refl _)
  · simp only [Iso.refl_hom, Category.comp_id, GeneralMarkedFibre.toMarkedFamily,
      Iso.hom_inv_id_assoc]
  · simpa only [Iso.refl_hom, Category.comp_id, GeneralMarkedFibre.restrictedStructure] using
      (GeneralMarkedFibre.restrictedFibreIso_ground K L ρ hc).symm
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]

theorem fieldMark_isPullback (i : Fin 4) :
    IsPullback (GeneralMarkedFibre.fieldMark K L ρ i)
      (GeneralMarkedFibre.openPoint K L ρ hc)
      (GeneralMarkedFibre.toMarkedFamily K L ρ hc) (mark K i) := by
  apply IsPullback.of_right ?_ (GeneralMarkedFibre.fieldMark_toMarkedFamily K L ρ hc i)
    (toMarkedFamily_isPullback K L ρ hc).flip
  rw [GeneralMarkedFibre.fieldMark_ground, mark_snd]
  exact IsPullback.of_horiz_isIso ⟨by simp only [Category.id_comp, Category.comp_id]⟩

instance fieldMark_closedImmersion (i : Fin 4) :
    IsClosedImmersion (GeneralMarkedFibre.fieldMark K L ρ i) := by
  let : IsProper (ProjectiveSmoothing.structureMorphism K) :=
    ProjectiveSmoothing.structureMorphism_proper K
  let : IsProper (GeneralFieldFibre.structureMorphism K L ρ) :=
    inferInstanceAs (IsProper (pullback.snd _ _))
  let : IsClosedImmersion (GeneralMarkedFibre.fieldMark K L ρ i ≫
      GeneralFieldFibre.structureMorphism K L ρ) := by
    rw [GeneralMarkedFibre.fieldMark_ground]
    infer_instance
  exact IsClosedImmersion.of_comp _ (GeneralFieldFibre.structureMorphism K L ρ)

/-- The actual closed images of the independently defined original field marks. -/
def fieldMarkedIdealData : (GeneralFieldFibre.Fibre K L ρ).IdealSheafData :=
  ⨅ i : Fin 4, (GeneralMarkedFibre.fieldMark K L ρ i).ker

theorem fieldMovingEvaluation_idealData (b : Bool) :
    (GeneralMarkedFibre.fieldMark K L ρ (if b then 3 else 2)).ker.comap
        (GeneralFieldFibre.quotientChart K L ρ) =
      (Spec.map (CommRingCat.ofHom
        (scalarMovingEvaluation L (GeneralFieldFibre.scalarValue K L ρ) b))).ker := by
  apply kernel_comap_of_isPullback _ _ _ (𝟙 (Spec (CommRingCat.of L)))
  exact (IsPullback.of_horiz_isIso_mono
    (show CommSq (𝟙 (Spec (CommRingCat.of L)))
      (Spec.map (CommRingCat.ofHom
        (scalarMovingEvaluation L (GeneralFieldFibre.scalarValue K L ρ) b)))
      (GeneralMarkedFibre.fieldMark K L ρ (if b then 3 else 2))
      (GeneralFieldFibre.quotientChart K L ρ) from
        ⟨by rw [Category.id_comp]; exact (fieldMovingEvaluation_chart K L ρ b).symm⟩)).flip

theorem fieldInfinity_preimage_Z (b : Bool) :
    GeneralMarkedFibre.fieldMark K L ρ (if b then 1 else 0) ⁻¹ᵁ
      (GeneralFieldFibre.quotientChart K L ρ).opensRange = ⊥ := by
  rw [GeneralFieldFibre.quotientChart_range]
  change GeneralMarkedFibre.fieldMark K L ρ (if b then 1 else 0) ⁻¹ᵁ
    (GeneralFieldFibre.toTotal K L ρ ⁻¹ᵁ standardChart K 2) = _
  rw [← Scheme.Hom.comp_preimage, GeneralMarkedFibre.fieldMark_total,
    Scheme.Hom.comp_preimage]
  cases b
  · change GeneralFieldFibre.fieldPoint K L ρ ⁻¹ᵁ
      (infinitySection K false ⁻¹ᵁ standardChart K 2) = _
    rw [infinitySection_preimage_chart]
    simp [ProjectiveNodeComponents.activeIndex]
  · change GeneralFieldFibre.fieldPoint K L ρ ⁻¹ᵁ
      (infinitySection K true ⁻¹ᵁ standardChart K 2) = _
    rw [infinitySection_preimage_chart]
    simp [ProjectiveNodeComponents.activeIndex]

theorem fieldInfinity_Z_idealData (b : Bool) :
    (GeneralMarkedFibre.fieldMark K L ρ (if b then 1 else 0)).ker.comap
        (GeneralFieldFibre.quotientChart K L ρ) = ⊤ := by
  have hd : Disjoint (Set.range (GeneralFieldFibre.quotientChart K L ρ))
      (Set.range (GeneralMarkedFibre.fieldMark K L ρ (if b then 1 else 0))) := by
    apply Set.disjoint_left.mpr
    rintro x ⟨a, rfl⟩ ⟨z, hz⟩
    have h : z ∈ GeneralMarkedFibre.fieldMark K L ρ (if b then 1 else 0) ⁻¹ᵁ
        (GeneralFieldFibre.quotientChart K L ρ).opensRange := ⟨a, hz.symm⟩
    rw [fieldInfinity_preimage_Z] at h
    exact h
  let := Scheme.isEmpty_pullback (GeneralFieldFibre.quotientChart K L ρ)
    (GeneralMarkedFibre.fieldMark K L ρ (if b then 1 else 0)) hd
  rw [← ker_fst_of_isClosedImmersion, Scheme.ker_eq_top_of_isEmpty]

theorem fieldMarkedIdealData_Z :
    (fieldMarkedIdealData K L ρ).comap (GeneralFieldFibre.quotientChart K L ρ) =
      (Spec.map (CommRingCat.ofHom
        (scalarMovingEvaluation L (GeneralFieldFibre.scalarValue K L ρ) false))).ker ⊓
      (Spec.map (CommRingCat.ofHom
        (scalarMovingEvaluation L (GeneralFieldFibre.scalarValue K L ρ) true))).ker := by
  rw [fieldMarkedIdealData, idealData_comap_iInf_open]
  have h0 := fieldInfinity_Z_idealData K L ρ false
  have h1 := fieldInfinity_Z_idealData K L ρ true
  have h2 := fieldMovingEvaluation_idealData K L ρ false
  have h3 := fieldMovingEvaluation_idealData K L ρ true
  simp only [Bool.false_eq_true, ↓reduceIte] at h0 h1 h2 h3
  apply le_antisymm
  · rw [← h2, ← h3]
    exact le_inf (iInf_le _ 2) (iInf_le _ 3)
  · apply le_iInf
    intro i
    fin_cases i
    · change _ ≤ (GeneralMarkedFibre.fieldMark K L ρ 0).ker.comap _
      rw [h0]; exact le_top
    · change _ ≤ (GeneralMarkedFibre.fieldMark K L ρ 1).ker.comap _
      rw [h1]; exact le_top
    · change _ ≤ (GeneralMarkedFibre.fieldMark K L ρ 2).ker.comap _
      rw [h2]; exact inf_le_left
    · change _ ≤ (GeneralMarkedFibre.fieldMark K L ρ 3).ker.comap _
      rw [h3]; exact inf_le_right

include hc in
theorem fieldMarkedIdealData_Z_top :
    ((fieldMarkedIdealData K L ρ).comap (GeneralFieldFibre.quotientChart K L ρ)).ideal
      ⟨⊤, isAffineOpen_top _⟩ = Ideal.span
        {(Scheme.ΓSpecIso (CommRingCat.of (GeneralFieldFibre.AffineQuotient K L ρ))).inv
          (scalarZNumerator L (GeneralFieldFibre.scalarValue K L ρ))} := by
  rw [fieldMarkedIdealData_Z]
  rw [Scheme.IdealSheafData.ideal_inf]
  change (Spec.map (CommRingCat.ofHom
      (scalarMovingEvaluation L (GeneralFieldFibre.scalarValue K L ρ) false))).ker.ideal _ ⊓
    (Spec.map (CommRingCat.ofHom
      (scalarMovingEvaluation L (GeneralFieldFibre.scalarValue K L ρ) true))).ker.ideal _ = _
  rw [specMap_kernel_top, specMap_kernel_top, ← Ideal.comap_inf]
  change (RingHom.ker (scalarMovingEvaluation L (GeneralFieldFibre.scalarValue K L ρ) false) ⊓
    RingHom.ker (scalarMovingEvaluation L (GeneralFieldFibre.scalarValue K L ρ) true)).comap
      (Scheme.ΓSpecIso (CommRingCat.of (GeneralFieldFibre.AffineQuotient K L ρ))).hom.hom = _
  rw [scalarZ_joint_kernel L _ hc]
  exact span_comap_equiv (Scheme.ΓSpecIso
    (CommRingCat.of (GeneralFieldFibre.AffineQuotient K L ρ))).commRingCatIsoToRingEquiv _

end FieldImageIdeal

section AffineKernelBaseChange
variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]

theorem quotientMap_isPushout (I : Ideal A) (f : A →+* C) :
    IsPushout (CommRingCat.ofHom (Ideal.Quotient.mk I)) (CommRingCat.ofHom f)
      (CommRingCat.ofHom (Ideal.quotientMap (I.map f) f Ideal.le_comap_map))
      (CommRingCat.ofHom (Ideal.Quotient.mk (I.map f))) := by
  have w : CommRingCat.ofHom (Ideal.Quotient.mk I) ≫
        CommRingCat.ofHom (Ideal.quotientMap (I.map f) f Ideal.le_comap_map) =
      CommRingCat.ofHom f ≫ CommRingCat.ofHom (Ideal.Quotient.mk (I.map f)) := rfl
  have hz (s : PushoutCocone (CommRingCat.ofHom (Ideal.Quotient.mk I))
      (CommRingCat.ofHom f)) :
      ∀ a ∈ I.map f, s.inr a = 0 := by
    change I.map f ≤ RingHom.ker s.inr.hom
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    change s.inr (f a) = 0
    have he := ConcreteCategory.congr_hom s.condition a
    change s.inl (Ideal.Quotient.mk I a) = s.inr (f a) at he
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero] at he
    exact he.symm
  refine ⟨⟨w⟩, ⟨PushoutCocone.IsColimit.mk w
    (fun s => CommRingCat.ofHom (Ideal.Quotient.lift (I.map f) s.inr.hom (hz s)))
    ?_ ?_ ?_⟩⟩
  · intro s
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro b
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact (ConcreteCategory.congr_hom s.condition a).symm
  · intro s
    rfl
  · intro s m _ hr
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro b
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ConcreteCategory.congr_hom hr a

theorem specQuotient_kernel_comap (I : Ideal A) (f : A →+* C) :
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))).ker.comap
        (Spec.map (CommRingCat.ofHom f)) =
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map f)))).ker := by
  let : IsClosedImmersion (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  apply kernel_comap_of_isPullback _ _ _
    (Spec.map (CommRingCat.ofHom (Ideal.quotientMap (I.map f) f Ideal.le_comap_map)))
  exact (isPullback_SpecMap_of_isPushout _ _ _ _ (quotientMap_isPushout I f)).flip

theorem specMap_kernel_comap_top (e : A →+* B) (he : Function.Surjective e)
    (f : A →+* C) :
    ((Spec.map (CommRingCat.ofHom e)).ker.comap (Spec.map (CommRingCat.ofHom f))).ideal
        ⟨⊤, isAffineOpen_top _⟩ =
      ((RingHom.ker e).map f).comap (Scheme.ΓSpecIso (CommRingCat.of C)).hom.hom := by
  let E := e.quotientKerEquivOfSurjective he
  have hE : CommRingCat.ofHom e = CommRingCat.ofHom (Ideal.Quotient.mk (RingHom.ker e)) ≫
      E.toCommRingCatIso.hom := rfl
  rw [hE, Spec.map_comp, Scheme.Hom.ker_comp_of_isIso,
    specQuotient_kernel_comap, specMap_kernel_top]
  simp only [CommRingCat.hom_ofHom, Ideal.mk_ker]

end AffineKernelBaseChange

section FieldInfinityIdeal
variable (L : Type u) [Field L] (ρ : Polynomial K →+* L)
    (hc : GeneralFieldFibre.scalarValue K L ρ ≠ 1)

theorem fieldMark_kernel_comap (i : Fin 4) :
    (mark K i).ker.comap (GeneralMarkedFibre.toMarkedFamily K L ρ hc) =
      (GeneralMarkedFibre.fieldMark K L ρ i).ker :=
  kernel_comap_of_isPullback _ _ _ _ (fieldMark_isPullback K L ρ hc i)

theorem fieldMark_native_infinity (b : Bool) (i : Fin 4) :
    (GeneralMarkedFibre.fieldMark K L ρ i).ker.comap
        (GeneralFieldFibre.polynomialChart K L ρ b) =
      ((mark K i).ker.comap (markedPolynomialChart K b)).comap
        (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (markedFieldMap K L ρ hc)))) := by
  rw [← fieldMark_kernel_comap K L ρ hc i, ← Scheme.IdealSheafData.comap_comp,
    markedFieldInfinityMap_original K L ρ hc b, Scheme.IdealSheafData.comap_comp]

theorem fieldMarkedIdealData_infinity (b : Bool) :
    (fieldMarkedIdealData K L ρ).comap (GeneralFieldFibre.polynomialChart K L ρ b) =
      (Spec.map (CommRingCat.ofHom (evalRingHom (0 : markedBaseRing K)))).ker.comap
        (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (markedFieldMap K L ρ hc)))) ⊓
      (Spec.map (CommRingCat.ofHom (evalRingHom (1 : markedBaseRing K)))).ker.comap
        (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (markedFieldMap K L ρ hc)))) ⊓
      (Spec.map (CommRingCat.ofHom (reciprocalEvaluation (markedParameter K)))).ker.comap
        (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (markedFieldMap K L ρ hc)))) := by
  rw [fieldMarkedIdealData, idealData_comap_iInf_open]
  simp_rw [fieldMark_native_infinity K L ρ hc b]
  have hz := congrArg (fun I => I.comap (Spec.map (CommRingCat.ofHom
    (Polynomial.mapRingHom (markedFieldMap K L ρ hc))))) (markedPolynomialChart_zero_idealData K b)
  have hs := congrArg (fun I => I.comap (Spec.map (CommRingCat.ofHom
    (Polynomial.mapRingHom (markedFieldMap K L ρ hc))))) (markedPolynomialChart_one_idealData K b)
  have hp := congrArg (fun I => I.comap (Spec.map (CommRingCat.ofHom
    (Polynomial.mapRingHom (markedFieldMap K L ρ hc)))))
      (markedPolynomialChart_reciprocal_idealData K b)
  have ho := congrArg (fun I => I.comap (Spec.map (CommRingCat.ofHom
    (Polynomial.mapRingHom (markedFieldMap K L ρ hc))))) (infinity_opposite_chart_idealData K b)
  rw [Scheme.IdealSheafData.comap_top] at ho
  apply le_antisymm
  · refine le_inf (le_inf ?_ ?_) ?_
    · rw [← hz]; exact iInf_le _ (if b then 1 else 0)
    · rw [← hs]; exact iInf_le _ (if !b then 3 else 2)
    · rw [← hp]; exact iInf_le _ (if b then 3 else 2)
  · apply le_iInf
    intro i
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hz hs hp ho
      fin_cases i
      · change _ ≤ ((mark K 0).ker.comap _).comap _
        rw [hz]; exact (inf_le_left.trans inf_le_left)
      · change _ ≤ ((mark K 1).ker.comap _).comap _
        rw [ho]; exact le_top
      · change _ ≤ ((mark K 2).ker.comap _).comap _
        rw [hp]; exact inf_le_right
      · change _ ≤ ((mark K 3).ker.comap _).comap _
        rw [hs]; exact inf_le_left.trans inf_le_right
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true] at hz hs hp ho
      fin_cases i
      · change _ ≤ ((mark K 0).ker.comap _).comap _
        rw [ho]; exact le_top
      · change _ ≤ ((mark K 1).ker.comap _).comap _
        rw [hz]; exact inf_le_left.trans inf_le_left
      · change _ ≤ ((mark K 2).ker.comap _).comap _
        rw [hs]; exact inf_le_left.trans inf_le_right
      · change _ ≤ ((mark K 3).ker.comap _).comap _
        rw [hp]; exact inf_le_right

include hc in
theorem fieldMarkedIdealData_infinity_top (b : Bool) :
    ((fieldMarkedIdealData K L ρ).comap (GeneralFieldFibre.polynomialChart K L ρ b)).ideal
        ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.span {(Scheme.ΓSpecIso (CommRingCat.of (Polynomial L))).inv
        (infinityNumerator (GeneralFieldFibre.scalarValue K L ρ))} := by
  have hrec : Function.Surjective (reciprocalEvaluation (markedParameter K)) :=
    (Localization.awayEquivAdjoin (markedParameter K)).symm.surjective.comp AdjoinRoot.mk_surjective
  rw [fieldMarkedIdealData_infinity K L ρ hc b, Scheme.IdealSheafData.ideal_inf,
    Scheme.IdealSheafData.ideal_inf]
  change _ ⊓ _ ⊓ _ = _
  rw [specMap_kernel_comap_top _ (Polynomial.eval_surjective (0 : markedBaseRing K)),
    specMap_kernel_comap_top _ (Polynomial.eval_surjective (1 : markedBaseRing K)),
    specMap_kernel_comap_top _ hrec]
  simp only [Polynomial.ker_evalRingHom, reciprocalEvaluation_kernel,
    Ideal.map_span, Set.image_singleton, map_zero, map_one,
    Polynomial.coe_mapRingHom, Polynomial.map_sub,
    Polynomial.map_one, Polynomial.map_X, Polynomial.map_C,
    Polynomial.map_mul, markedFieldMap_parameter, sub_zero]
  rw [← Ideal.comap_inf, ← Ideal.comap_inf]
  have h := infinity_joint_kernel (GeneralFieldFibre.scalarValue K L ρ)
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hc))
  rw [Polynomial.ker_evalRingHom, Polynomial.ker_evalRingHom, reciprocalEvaluation_kernel] at h
  simp only [map_zero, map_one, sub_zero] at h
  rw [h]
  exact span_comap_equiv
    (Scheme.ΓSpecIso (CommRingCat.of (Polynomial L))).commRingCatIsoToRingEquiv _

end FieldInfinityIdeal

section FibreIdealComparison
variable (L : Type u) [Field L] (ρ : Polynomial K →+* L)
    (hc : GeneralFieldFibre.scalarValue K L ρ ≠ 1)

theorem specIdeal_eq_quotient_kernel {A : Type u} [CommRing A]
    (I : (Spec (CommRingCat.of A)).IdealSheafData) (q : A)
    (hq : I.ideal ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.span {(Scheme.ΓSpecIso (CommRingCat.of A)).inv q}) :
    I = (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {q})))).ker := by
  apply Scheme.IdealSheafData.ext_of_isAffine
  rw [hq, specMap_kernel_top]
  simp only [CommRingCat.hom_ofHom, Ideal.mk_ker]
  exact (span_comap_equiv (Scheme.ΓSpecIso
    (CommRingCat.of A)).commRingCatIsoToRingEquiv q).symm

theorem markedIdealData_infinity_quotient (b : Bool) :
    (markedIdealData K).comap (markedPolynomialChart K b) =
      (Spec.map (CommRingCat.ofHom
        (Ideal.Quotient.mk (Ideal.span {infinityNumerator (markedParameter K)})))).ker :=
  specIdeal_eq_quotient_kernel _ _ (markedIdealData_infinity_top K b)

theorem markedIdealData_Z_quotient :
    (markedIdealData K).comap (markedZChart K) =
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
        (Ideal.span {algebraMap _ (markedZRing K) (zNumerator K)})))).ker :=
  specIdeal_eq_quotient_kernel _ _ (markedIdealData_Z_top K)

theorem actualFieldMarkedIdeal_comap_infinity (b : Bool) :
    (((markedIdealData K).comap (GeneralMarkedFibre.toMarkedFamily K L ρ hc)).comap
        (GeneralFieldFibre.polynomialChart K L ρ b)).ideal ⟨⊤, isAffineOpen_top _⟩ =
      ((fieldMarkedIdealData K L ρ).comap
        (GeneralFieldFibre.polynomialChart K L ρ b)).ideal ⟨⊤, isAffineOpen_top _⟩ := by
  rw [← Scheme.IdealSheafData.comap_comp, markedFieldInfinityMap_original,
    Scheme.IdealSheafData.comap_comp, markedIdealData_infinity_quotient,
    specQuotient_kernel_comap, specMap_kernel_top]
  simp only [CommRingCat.hom_ofHom, Ideal.mk_ker]
  rw [Ideal.map_span, Set.image_singleton, markedFieldInfinityMap_numerator,
    fieldMarkedIdealData_infinity_top K L ρ hc b]
  exact span_comap_equiv
    (Scheme.ΓSpecIso (CommRingCat.of (Polynomial L))).commRingCatIsoToRingEquiv _

theorem actualFieldMarkedIdeal_comap_Z :
    (((markedIdealData K).comap (GeneralMarkedFibre.toMarkedFamily K L ρ hc)).comap
        (GeneralFieldFibre.quotientChart K L ρ)).ideal ⟨⊤, isAffineOpen_top _⟩ =
      ((fieldMarkedIdealData K L ρ).comap
        (GeneralFieldFibre.quotientChart K L ρ)).ideal ⟨⊤, isAffineOpen_top _⟩ := by
  rw [← Scheme.IdealSheafData.comap_comp, markedFieldZMap_original,
    Scheme.IdealSheafData.comap_comp, markedIdealData_Z_quotient,
    specQuotient_kernel_comap, specMap_kernel_top]
  simp only [CommRingCat.hom_ofHom, Ideal.mk_ker]
  rw [Ideal.map_span, Set.image_singleton, markedFieldZMap_numerator,
    fieldMarkedIdealData_Z_top K L ρ hc]
  exact span_comap_equiv
    (Scheme.ΓSpecIso (CommRingCat.of
      (GeneralFieldFibre.AffineQuotient K L ρ))).commRingCatIsoToRingEquiv _

theorem fieldIdeal_ext_of_chart_comaps
    {I J : (GeneralFieldFibre.Fibre K L ρ).IdealSheafData}
    (h : ∀ i : Fin 3, I.comap (GeneralFieldFibre.chartMap K L ρ i) =
      J.comap (GeneralFieldFibre.chartMap K L ρ i)) : I = J := by
  have ha (i : Fin 3) : IsAffine (GeneralFieldFibre.chartModel K L ρ i) := by
    fin_cases i <;> dsimp [GeneralFieldFibre.chartModel] <;> infer_instance
  let U : Fin 3 → (GeneralFieldFibre.Fibre K L ρ).affineOpens := fun i =>
    ⟨GeneralFieldFibre.chartMap K L ρ i ''ᵁ ⊤,
      (isAffineOpen_top _).image_of_isOpenImmersion (GeneralFieldFibre.chartMap K L ρ i)⟩
  apply Scheme.IdealSheafData.ext_of_iSup_eq_top U
    (by
      simp only [U, Scheme.Hom.image_top_eq_opensRange, GeneralFieldFibre.chartMap_range]
      exact GeneralFieldFibre.chartOpens_cover K L ρ)
  intro i
  have he := congrArg (fun A => A.ideal ⟨⊤, isAffineOpen_top _⟩) (h i)
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
    Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion] at he
  exact Ideal.comap_injective_of_surjective
    ((GeneralFieldFibre.chartMap K L ρ i).appIso ⊤).inv.hom
    (ConcreteCategory.bijective_of_isIso _).2 he

/-- Actual marked-divisor formation on U commutes with every original field point in U. -/
theorem actual_field_markedIdealData_comap :
    (markedIdealData K).comap (GeneralMarkedFibre.toMarkedFamily K L ρ hc) =
      fieldMarkedIdealData K L ρ := by
  apply fieldIdeal_ext_of_chart_comaps K L ρ
  intro i
  have : IsAffine (GeneralFieldFibre.chartModel K L ρ i) := by
    fin_cases i <;> dsimp [GeneralFieldFibre.chartModel] <;> infer_instance
  apply Scheme.IdealSheafData.ext_of_isAffine
  fin_cases i
  · exact actualFieldMarkedIdeal_comap_infinity K L ρ hc false
  · exact actualFieldMarkedIdeal_comap_infinity K L ρ hc true
  · exact actualFieldMarkedIdeal_comap_Z K L ρ hc

def actualFieldMarkedIdealIso :
    ((markedIdealData K).comap (GeneralMarkedFibre.toMarkedFamily K L ρ hc)).subscheme ≅
      (fieldMarkedIdealData K L ρ).subscheme where
  hom := Scheme.IdealSheafData.inclusion (actual_field_markedIdealData_comap K L ρ hc).ge
  inv := Scheme.IdealSheafData.inclusion (actual_field_markedIdealData_comap K L ρ hc).le
  hom_inv_id := by
    apply (cancel_mono
      ((markedIdealData K).comap
        (GeneralMarkedFibre.toMarkedFamily K L ρ hc)).subschemeι).mp
    simp only [Category.assoc, Scheme.IdealSheafData.inclusion_subschemeι, Category.id_comp]
  inv_hom_id := by
    apply (cancel_mono (fieldMarkedIdealData K L ρ).subschemeι).mp
    simp only [Category.assoc, Scheme.IdealSheafData.inclusion_subschemeι, Category.id_comp]

/-- A genuine iso of the literal fibre product of the original marked divisor. -/
def actualMarkedDivisorFieldFibreIso :
    pullback (GeneralMarkedFibre.toMarkedFamily K L ρ hc) (markedIdealData K).subschemeι ≅
      (fieldMarkedIdealData K L ρ).subscheme :=
  ((markedIdealData K).comapIso (GeneralMarkedFibre.toMarkedFamily K L ρ hc)).symm ≪≫
    actualFieldMarkedIdealIso K L ρ hc

@[reassoc] theorem actualMarkedDivisorFieldFibreIso_inv_first :
    (actualMarkedDivisorFieldFibreIso K L ρ hc).inv ≫ pullback.fst _ _ =
      (fieldMarkedIdealData K L ρ).subschemeι := by
  rw [actualMarkedDivisorFieldFibreIso, Iso.trans_inv, Iso.symm_inv, Category.assoc,
    Scheme.IdealSheafData.comapIso_hom_fst]
  exact Scheme.IdealSheafData.inclusion_subschemeι _

end FibreIdealComparison

section TensorKernelNormalizations
variable (L : Type u) [Field L] (ρ : Polynomial K →+* L)
    (hc : GeneralFieldFibre.scalarValue K L ρ ≠ 1)

@[simp] theorem scalarInfinityKernelEquiv_apply (c : L) (hc : c ≠ 1) (r : Polynomial L) :
    (scalarInfinityKernelEquiv L c hc r : Polynomial L) = r * infinityNumerator c := rfl

@[simp] theorem markedInfinityKernelEquiv_apply (r : Polynomial (markedBaseRing K)) :
    (markedInfinityKernelEquiv K r : Polynomial (markedBaseRing K)) =
      r * infinityNumerator (markedParameter K) := rfl

/-- On pure tensors this is the actual base-change inclusion, not a chosen rank-one bijection. -/
theorem markedInfinityKernelSpecializationIso_tmul :
    letI : Algebra (Polynomial (markedBaseRing K)) (Polynomial L) :=
      (Polynomial.mapRingHom (markedFieldMap K L ρ hc)).toAlgebra
    ∀ (a : Polynomial L)
      (v : (RingHom.ker (evalRingHom (0 : markedBaseRing K)) ⊓
        RingHom.ker (evalRingHom (1 : markedBaseRing K)) ⊓
          RingHom.ker (reciprocalEvaluation (markedParameter K)) :
            Ideal (Polynomial (markedBaseRing K)))),
      (markedInfinityKernelSpecializationIso K L ρ hc (a ⊗ₜ v) : Polynomial L) =
        a * Polynomial.mapRingHom (markedFieldMap K L ρ hc)
          (v : Polynomial (markedBaseRing K)) := by
  let : Algebra (Polynomial (markedBaseRing K)) (Polynomial L) :=
    (Polynomial.mapRingHom (markedFieldMap K L ρ hc)).toAlgebra
  intro a v
  have hv := congrArg Subtype.val ((markedInfinityKernelEquiv K).apply_symm_apply v)
  rw [markedInfinityKernelEquiv_apply] at hv
  simp only [markedInfinityKernelSpecializationIso, LinearEquiv.trans_apply,
    TensorProduct.AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply,
    TensorProduct.AlgebraTensorModule.rid_tmul, scalarInfinityKernelEquiv_apply]
  rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, ← hv, map_mul,
    markedFieldInfinityMap_numerator]
  ring

/-- The same actual tensor inclusion on the quotient Z chart, also when c=0. -/
theorem markedZKernelSpecializationIso_tmul :
    letI : Algebra (markedZRing K) (GeneralFieldFibre.AffineQuotient K L ρ) :=
      (markedFieldZMap K L ρ hc).toAlgebra
    ∀ (a : GeneralFieldFibre.AffineQuotient K L ρ)
      (v : (RingHom.ker (markedMovingMap K false) ⊓ RingHom.ker (markedMovingMap K true) :
        Ideal (markedZRing K))),
      (markedZKernelSpecializationIso K L ρ hc (a ⊗ₜ v) :
          GeneralFieldFibre.AffineQuotient K L ρ) =
        a * markedFieldZMap K L ρ hc (v : markedZRing K) := by
  let : Algebra (markedZRing K) (GeneralFieldFibre.AffineQuotient K L ρ) :=
    (markedFieldZMap K L ρ hc).toAlgebra
  intro a v
  have hv := congrArg Subtype.val ((markedZKernelEquiv K).apply_symm_apply v)
  rw [markedZKernelEquiv_apply] at hv
  simp only [markedZKernelSpecializationIso, LinearEquiv.trans_apply,
    TensorProduct.AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply,
    TensorProduct.AlgebraTensorModule.rid_tmul, scalarZKernelEquiv_apply]
  rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, ← hv, map_mul, markedFieldZMap_numerator]
  ring

end TensorKernelNormalizations

end WP.Geometry.OriginalMarkedCartier
