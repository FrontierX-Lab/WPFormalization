import Papers.WP.Proof.AlgebraicGeometry.ActualNodalCurveFiniteProjectiveLineMap
import Papers.WP.Proof.AlgebraicGeometry.ActualProjectiveLinePositivePowerSectionRing
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneSectionProjFlatBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjAffineSubcover

/-! The actual finite map supplies a positive line atlas on the source curve
and recovers that curve as Proj of its genuine section ring over the field. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents WP.Geometry.Prestable
open WP.AlgebraicGeometry.ProjectiveH1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}}

private abbrev O (i : Bool) := (linePolynomialChart K i).opensRange
private abbrev u := linePositivePowerTransitionFamily K 1

/-- The inverse images of the original two polynomial charts. -/
abbrev actualFiniteProjectiveLinePullbackOpen (f : X ⟶ projectiveLine K) (i : Bool) : X.Opens :=
  f ⁻¹ᵁ O (K := K) i

/-- The original degree-one transitions pulled back to the source curve. -/
def actualFiniteProjectiveLinePullbackTransition (f : X ⟶ projectiveLine K) (i j : Bool) :
    Γ(X, actualFiniteProjectiveLinePullbackOpen f i ⊓ actualFiniteProjectiveLinePullbackOpen f j) :=
  actualZariskiGluedLine_restrictTransition (O (K := K)) (u (K := K)) f i j

private abbrev V := @actualFiniteProjectiveLinePullbackOpen
private abbrev v := @actualFiniteProjectiveLinePullbackTransition

private abbrev r {Y : Scheme.{0}} {U W : Y.Opens} (h : W ≤ U) :
    Γ(Y, U) →+* Γ(Y, W) := (Y.presheaf.map (homOfLE h).op).hom

private theorem restrict_comp {Y : Scheme.{0}} {U W T : Y.Opens} (h : W ≤ U) (k : T ≤ W)
    (a : Γ(Y, U)) : r k (r h a) = r (k.trans h) a := by
  change (Y.presheaf.map (homOfLE k).op ((Y.presheaf.map (homOfLE h).op) a)) = _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

private theorem projectiveLineTransition_diag (i : Bool) :
    r (show O (K := K) i ≤ O (K := K) i ⊓ O (K := K) i from le_inf le_rfl le_rfl)
      (u (K := K) i i) = 1 := by
  cases i <;> exact map_one _

private theorem projectiveLineTransition_cocycle (i j k : Bool) :
    let T := O (K := K) i ⊓ (O (K := K) j ⊓ O (K := K) k)
    r (show T ≤ O (K := K) i ⊓ O (K := K) j from le_inf inf_le_left
      (inf_le_right.trans inf_le_left)) (u (K := K) i j) *
      r (show T ≤ O (K := K) j ⊓ O (K := K) k from inf_le_right) (u (K := K) j k) =
      r (show T ≤ O (K := K) i ⊓ O (K := K) k from le_inf inf_le_left
        (inf_le_right.trans inf_le_right)) (u (K := K) i k) := by
  cases i <;> cases j <;> cases k <;>
    simp only [linePositivePowerTransitionFamily, map_one, restrict_comp, one_mul, mul_one]
  all_goals rw [← map_mul]
  · rw [Units.inv_mul, map_one]
  · rw [Units.mul_inv, map_one]

private theorem restrict_app (f : X ⟶ projectiveLine K) {U W : (projectiveLine K).Opens}
    (h : W ≤ U) (a : Γ(projectiveLine K, U)) :
    r (f.preimage_mono h) (f.app U a) = f.app W (r h a) :=
  (ConcreteCategory.congr_hom (f.naturality (homOfLE h).op) a).symm

private theorem pullbackTransition_diag (f : X ⟶ projectiveLine K) (i : Bool) :
    r (show V f i ≤ V f i ⊓ V f i from le_inf le_rfl le_rfl) (v f i i) = 1 := by
  let h : O (K := K) i ≤ O (K := K) i ⊓ O (K := K) i := le_inf le_rfl le_rfl
  change r (f.preimage_mono h) (f.app _ (u (K := K) i i)) = 1
  rw [restrict_app f h, projectiveLineTransition_diag, map_one]

private theorem pullbackTransition_cocycle (f : X ⟶ projectiveLine K) (i j k : Bool) :
    let T := V f i ⊓ (V f j ⊓ V f k)
    r (show T ≤ V f i ⊓ V f j from le_inf inf_le_left
      (inf_le_right.trans inf_le_left)) (v f i j) *
      r (show T ≤ V f j ⊓ V f k from inf_le_right) (v f j k) =
      r (show T ≤ V f i ⊓ V f k from le_inf inf_le_left
        (inf_le_right.trans inf_le_right)) (v f i k) := by
  let T := O (K := K) i ⊓ (O (K := K) j ⊓ O (K := K) k)
  let hij : T ≤ O (K := K) i ⊓ O (K := K) j :=
    le_inf inf_le_left (inf_le_right.trans inf_le_left)
  let hjk : T ≤ O (K := K) j ⊓ O (K := K) k := inf_le_right
  let hik : T ≤ O (K := K) i ⊓ O (K := K) k :=
    le_inf inf_le_left (inf_le_right.trans inf_le_right)
  change r (f.preimage_mono hij) (f.app _ (u (K := K) i j)) *
    r (f.preimage_mono hjk) (f.app _ (u (K := K) j k)) =
      r (f.preimage_mono hik) (f.app _ (u (K := K) i k))
  rw [restrict_app f hij, restrict_app f hjk, restrict_app f hik, ← map_mul,
    projectiveLineTransition_cocycle]

/-- The actual invertible module on the original source, glued by the
pulled-back standard degree-one transition. -/
def actualFiniteProjectiveLinePullbackLine (f : X ⟶ projectiveLine K) : X.Modules :=
  actualZariskiGluedLine (V f) (v f)

/-- The atlas line is canonically the scheme-module pullback of the original
projective line's genuine degree-one line. -/
def actualFiniteProjectiveLinePullbackLine_iso (f : X ⟶ projectiveLine K) :
    (Scheme.Modules.pullback f).obj (actualProjectiveLinePositivePower K 1) ≅
      actualFiniteProjectiveLinePullbackLine f :=
  actualZariskiGluedLine_pullbackIso (O (K := K)) (u (K := K))
    (projectiveLineTransition_diag (K := K)) (projectiveLineTransition_cocycle (K := K))
    f (lineTwoChartCover K).iSup_opensRange

/-- Each actual inverse-image chart has its unit frame for the pulled-back line. -/
def actualFiniteProjectiveLinePullbackLine_frame
    (f : X ⟶ projectiveLine K) (i : Bool) :
    (actualFiniteProjectiveLinePullbackLine f).over (V f i) ≅
      SheafOfModules.unit (X.ringCatSheaf.over (V f i)) :=
  actualZariskiGluedLine_overFrame (V f) (v f) (pullbackTransition_diag f)
    (pullbackTransition_cocycle f) i

/-- The genuine pulled-back degree-one line is locally free. -/
theorem actualFiniteProjectiveLinePullbackLine_locallyFree (f : X ⟶ projectiveLine K) :
    (actualFiniteProjectiveLinePullbackLine f).IsLocallyFree := by
  apply actualZariskiGluedLine_locallyFree (V f) (v f) (pullbackTransition_diag f)
    (pullbackTransition_cocycle f)
  change (⨆ i, f ⁻¹ᵁ O (K := K) i) = ⊤
  have hCover : iSup (O (K := K)) = ⊤ := (lineTwoChartCover K).iSup_opensRange
  rw [← f.preimage_iSup, hCover, f.preimage_top]

/-- Every strictly positive power of the original pulled-back degree-one
transitions has genuine global sections with affine nonvanishing cover. -/
theorem actualFiniteProjectiveLinePullback_affinePositiveCover
    (f : X ⟶ projectiveLine K) [IsFinite f] {d : ℕ} (hd : 0 < d) (x : X) :
    ∃ s : actualZariskiLinePowerSections (V f) (v f) d,
      IsAffineOpen (actualZariskiLinePowerSections_nonvanishing (V f) (v f) s) ∧
        x ∈ actualZariskiLinePowerSections_nonvanishing (V f) (v f) s := by
  obtain ⟨s, hs, hx⟩ := actualProjectiveLinePositivePowerSectionRing_hasAffinePositiveCover
    K hd (f x)
  refine ⟨actualZariskiLinePowerSections_pullback (O (K := K)) (u (K := K)) f d s, ?_⟩
  have h := actualZariskiLinePowerSections_nonvanishing_pullback (O (K := K)) (u (K := K)) f s
  change actualZariskiLinePowerSections_nonvanishing (V f) (v f)
    (actualZariskiLinePowerSections_pullback (O (K := K)) (u (K := K)) f d s) = _ at h
  rw [h]
  exact ⟨hs.preimage f, hx⟩

private theorem baseTransition_isUnit (i j : Bool) : IsUnit (u (K := K) i j) := by
  cases i <;> cases j
  · exact isUnit_one
  · exact (Units.isUnit _).map _
  · exact (Units.isUnit _).map _
  · exact isUnit_one

private theorem transition_isUnit (f : X ⟶ projectiveLine K) (i j : Bool) :
    IsUnit (v f i j) :=
  (baseTransition_isUnit (K := K) i j).map (f.app (O (K := K) i ⊓ O (K := K) j)).hom

private theorem affineChart (f : X ⟶ projectiveLine K) [IsFinite f] (i : Bool) :
    IsAffineOpen ((⊤ : X.Opens) ⊓ V f i) := by
  rw [top_inf_eq]
  exact (isAffineOpen_opensRange (linePolynomialChart K i)).preimage f

private theorem affineOverlap (f : X ⟶ projectiveLine K) [IsFinite f] (i j : Bool) :
    IsAffineOpen ((⊤ : X.Opens) ⊓ (V f i ⊓ V f j)) := by
  rw [top_inf_eq]
  change IsAffineOpen (f ⁻¹ᵁ (O (K := K) i ⊓ O (K := K) j))
  have hAffine (b : Bool) : IsAffineOpen (O (K := K) b) :=
    isAffineOpen_opensRange (linePolynomialChart K b)
  have hOverlap : IsAffineOpen (O (K := K) false ⊓ O (K := K) true) :=
    lineOverlap_range K ▸ isAffineOpen_opensRange (lineOverlap K)
  cases i <;> cases j
  · rw [inf_idem]
    exact (hAffine false).preimage f
  · exact hOverlap.preimage f
  · rw [inf_comm]
    exact hOverlap.preimage f
  · rw [inf_idem]
    exact (hAffine true).preimage f

private theorem hasPositiveCover (f : X ⟶ projectiveLine K) [IsFinite f] :
    actualZariskiLineSectionProj_hasPositiveCover (V f) (v f) := by
  intro x
  obtain ⟨s, _, hs⟩ := actualFiniteProjectiveLinePullback_affinePositiveCover f
    (Nat.zero_lt_one) x
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hs
  exact ⟨1, Nat.zero_lt_one, s, i, hi⟩

private def absoluteReconstruction (f : X ⟶ projectiveLine K) [IsFinite f] :
    X ≅ Proj (actualZariskiLineSectionRing_grade (V f) (v f)) := by
  let q := f ≫ lineStructureMorphism K
  let : IsProper (lineStructureMorphism K) :=
    WP.Geometry.ProjectiveLineRigidity.lineStructure_proper K
  let : IsProper q := inferInstanceAs (IsProper (f ≫ lineStructureMorphism K))
  let m := actualZariskiLineSectionProj_comparison (V f) (v f) (transition_isUnit f)
    (hasPositiveCover f)
  let : IsIso m := actualZariskiLineSectionProj_isIso_of_affinePositiveSubcover
    (V f) (v f) (affineChart f) (affineOverlap f) (transition_isUnit f) q (fun x => by
      obtain ⟨s, hs⟩ := actualFiniteProjectiveLinePullback_affinePositiveCover f
        (Nat.zero_lt_one) x
      exact ⟨1, Nat.zero_lt_one, s, hs⟩)
  exact asIso m

private theorem absoluteReconstruction_over (f : X ⟶ projectiveLine K) [IsFinite f] :
    (absoluteReconstruction f).hom ≫
      gradedProjToCoefficients (actualZariskiLineSectionRing_grade (V f) (v f)) ≫
        Spec.map (CurveGenus.affineGroundConstantsTop (f ≫ lineStructureMorphism K)) =
      f ≫ lineStructureMorphism K := by
  rw [← Category.assoc, absoluteReconstruction, asIso_hom,
    actualZariskiLineSectionProj_comparison_over]
  rw [CurveGenus.affineGroundConstantsTop, Spec.map_comp, ← Category.assoc,
    ← Scheme.toSpecΓ_naturality, Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

/-- A finite source is recovered as the projective spectrum of the actual
graded section ring of the pulled-back positive line atlas over the field. -/
def actualFiniteProjectiveLinePullback_groundProj (f : X ⟶ projectiveLine K) [IsFinite f] :
    Proj (actualAffineSectionRing_grade (f ≫ lineStructureMorphism K) (V f) (v f)) ≅ X :=
  actualAffineSectionRing_groundProjIso (f ≫ lineStructureMorphism K) (V f) (v f) ≪≫
    (absoluteReconstruction f).symm

/-- The reconstruction respects the original morphism to the same ground field. -/
theorem actualFiniteProjectiveLinePullback_groundProj_over
    (f : X ⟶ projectiveLine K) [IsFinite f] :
    (actualFiniteProjectiveLinePullback_groundProj f).hom ≫ f ≫ lineStructureMorphism K =
      gradedProjToCoefficients (actualAffineSectionRing_grade
        (f ≫ lineStructureMorphism K) (V f) (v f)) := by
  let q := f ≫ lineStructureMorphism K
  let e := actualAffineSectionRing_groundProjIso q (V f) (v f)
  let a := absoluteReconstruction f
  have hq : a.inv ≫ q =
      gradedProjToCoefficients (actualZariskiLineSectionRing_grade (V f) (v f)) ≫
        Spec.map (CurveGenus.affineGroundConstantsTop q) :=
    (congrArg (fun t : X ⟶ Spec (CommRingCat.of K) => a.inv ≫ t)
      (absoluteReconstruction_over f).symm).trans (a.inv_hom_id_assoc _)
  change (e.hom ≫ a.inv) ≫ q = _
  rw [Category.assoc, hq]
  exact actualAffineSectionRing_groundProjIso_toBase q (V f) (v f)

/-- The original reduced prestable field fibre has a positive section Proj
presentation, with the original ground map, obtained by its actual finite map. -/
theorem exists_actualNodalCurve_positiveGroundProj [IsAlgClosed K] [IsReduced X]
    {genus : ℕ} (q : X ⟶ Spec (CommRingCat.of K)) (F : PrestableFieldFibre q genus) :
    ∃ f : X ⟶ projectiveLine K, ∃ _ : IsFinite f,
      ∃ e : Proj (actualAffineSectionRing_grade (f ≫ lineStructureMorphism K) (V f) (v f)) ≅ X,
        f ≫ lineStructureMorphism K = q ∧
          e.hom ≫ q = gradedProjToCoefficients (actualAffineSectionRing_grade
            (f ≫ lineStructureMorphism K) (V f) (v f)) := by
  obtain ⟨f, hf, hfFinite⟩ := exists_actualNodalCurve_finiteProjectiveLineMap q F
  let : IsFinite f := hfFinite
  exact ⟨f, hfFinite, actualFiniteProjectiveLinePullback_groundProj f, hf,
    hf ▸ actualFiniteProjectiveLinePullback_groundProj_over f⟩

end WP.AlgebraicGeometry.MarkedCurves
