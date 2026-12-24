import Papers.WP.Proof.AlgebraicGeometry.ActualOpenCoverComparison
import Mathlib.AlgebraicGeometry.Pullbacks

/-! The charts and their pairwise overlaps after base change are the
actual pullbacks of the corresponding charts and overlaps of a glued scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

universe u

variable {S T : Scheme.{u}} (s : T ⟶ S)

/-- The chart map induced by scalar extension, retaining both projections. -/
def actualScalarChartMap {A B : Scheme.{u}} (p : A ⟶ S) (q : B ⟶ S)
    (f : B ⟶ A) (h : f ≫ p = q) : pullback s q ⟶ pullback s p :=
  pullback.lift (pullback.fst s q) (pullback.snd s q ≫ f)
    (by rw [Category.assoc, h, pullback.condition])

@[reassoc (attr := simp)]
theorem actualScalarChartMap_fst {A B : Scheme.{u}} (p : A ⟶ S) (q : B ⟶ S)
    (f : B ⟶ A) (h : f ≫ p = q) :
    actualScalarChartMap s p q f h ≫ pullback.fst s p = pullback.fst s q :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem actualScalarChartMap_snd {A B : Scheme.{u}} (p : A ⟶ S) (q : B ⟶ S)
    (f : B ⟶ A) (h : f ≫ p = q) :
    actualScalarChartMap s p q f h ≫ pullback.snd s p = pullback.snd s q ≫ f :=
  pullback.lift_snd _ _ _

theorem actualScalarChartMap_isPullback {A B : Scheme.{u}} (p : A ⟶ S) (q : B ⟶ S)
    (f : B ⟶ A) (h : f ≫ p = q) :
    IsPullback (actualScalarChartMap s p q f h) (pullback.snd s q) (pullback.snd s p) f := by
  apply IsPullback.of_right (h₁₂ := pullback.fst s p) (h₂₂ := p)
    (v₁₃ := s) _ (actualScalarChartMap_snd s p q f h) (IsPullback.of_hasPullback s p)
  rw [actualScalarChartMap_fst, h]
  exact IsPullback.of_hasPullback s q

variable (D : Scheme.GlueData.{u}) (p : D.glued ⟶ S)

private abbrev chart (i : D.J) := D.ι i ≫ p
private abbrev left (i j : D.J) := D.f i j
private abbrev right (i j : D.J) := D.t i j ≫ D.f j i
private abbrev pair (i j : D.J) := left D i j ≫ chart D p i

/-- The changed chart in the actual scalar extension of the glued scheme. -/
def actualScalarGluedAtlasChart (i : D.J) :
    pullback s (chart D p i) ⟶ pullback s p :=
  actualScalarChartMap s p (chart D p i) (D.ι i) rfl

/-- The first projection of the actual changed overlap. -/
def actualScalarGluedAtlasPairLeft (i j : D.J) :
    pullback s (pair D p i j) ⟶ pullback s (chart D p i) :=
  actualScalarChartMap s (chart D p i) (pair D p i j) (left D i j) rfl

/-- The second projection of the actual changed overlap. -/
def actualScalarGluedAtlasPairRight (i j : D.J) :
    pullback s (pair D p i j) ⟶ pullback s (chart D p j) :=
  actualScalarChartMap s (chart D p j) (pair D p i j) (right D i j) (by
    simpa only [chart, pair, left, right, Category.assoc] using D.glue_condition_assoc i j p)

theorem actualScalarGluedAtlasChart_isPullback (i : D.J) :
    IsPullback (actualScalarGluedAtlasChart s D p i) (pullback.snd s (chart D p i))
      (pullback.snd s p) (D.ι i) := actualScalarChartMap_isPullback s _ _ _ _

instance (i : D.J) : IsOpenImmersion (actualScalarGluedAtlasChart s D p i) :=
  MorphismProperty.of_isPullback (actualScalarGluedAtlasChart_isPullback s D p i).flip inferInstance

/-- The actual scalar extensions of the charts cover the scalar extension
of the glued scheme. -/
theorem actualScalarGluedAtlasChart_covers (y : (pullback (C := Scheme) s p : Scheme)) :
    ∃ i, y ∈ Set.range (actualScalarGluedAtlasChart s D p i) := by
  let U : Scheme.OpenCover (pullback s p) := D.openCover.pullback₁ (pullback.snd s p)
  obtain ⟨i, z, hz⟩ := U.exists_eq y
  let e := (actualScalarGluedAtlasChart_isPullback s D p i).isoPullback
  refine ⟨i, e.inv z, ?_⟩
  rw [← Scheme.Hom.comp_apply, IsPullback.isoPullback_inv_fst]
  exact hz

/-- An actual overlap after scalar extension is the pullback of the two
actual changed chart immersions. -/
theorem actualScalarGluedAtlasPair_isPullback (i j : D.J) :
    IsPullback (actualScalarGluedAtlasPairLeft s D p i j)
      (actualScalarGluedAtlasPairRight s D p i j)
      (actualScalarGluedAtlasChart s D p i) (actualScalarGluedAtlasChart s D p j) := by
  let l := actualScalarGluedAtlasPairLeft s D p i j
  let r := actualScalarGluedAtlasPairRight s D p i j
  let a := actualScalarGluedAtlasChart s D p i
  let b := actualScalarGluedAtlasChart s D p j
  have M : IsPullback (left D i j) (right D i j) (D.ι i) (D.ι j) :=
    IsPullback.of_isLimit (D.vPullbackConeIsLimit i j)
  have L : IsPullback l (pullback.snd s (pair D p i j))
      (pullback.snd s (chart D p i)) (left D i j) :=
    actualScalarChartMap_isPullback s _ _ _ _
  have h₁ : r ≫ pullback.snd s (chart D p j) =
      pullback.snd s (pair D p i j) ≫ right D i j :=
    actualScalarChartMap_snd s _ _ _ _
  have h₂ : a ≫ pullback.snd s p = pullback.snd s (chart D p i) ≫ D.ι i :=
    actualScalarChartMap_snd s _ _ _ _
  have R : IsPullback (r ≫ pullback.snd s (chart D p j)) l (D.ι j)
      (a ≫ pullback.snd s p) := by
    rw [h₁, h₂]
    exact (L.paste_vert M).flip
  have h : r ≫ b = l ≫ a := by
    apply pullback.hom_ext
    · simp only [l, r, a, b, actualScalarGluedAtlasChart, actualScalarGluedAtlasPairLeft,
        actualScalarGluedAtlasPairRight, Category.assoc, actualScalarChartMap_fst]
    · simp only [l, r, a, b, actualScalarGluedAtlasChart, actualScalarGluedAtlasPairLeft,
        actualScalarGluedAtlasPairRight, Category.assoc, actualScalarChartMap_snd,
        actualScalarChartMap_snd_assoc, right, left]
      exact congrArg (pullback.snd s (pair D p i j) ≫ ·) (D.glue_condition i j)
  exact (R.of_right h (actualScalarGluedAtlasChart_isPullback s D p j).flip).flip

/-- Once every original chart and pair of overlapping charts is Cartesian
over the model, the original scheme itself is the scalar extension of the
actual scheme glued from that model. -/
theorem exists_actualSchemeIso_baseChange_gluedAtlas
    {X : Scheme.{u}} (q : X ⟶ T) (U : X.OpenCover.{u}) (index : D.J ≃ U.I₀)
    (a : ∀ i, U.X (index i) ⟶ D.U i)
    (ha : ∀ i, IsPullback (U.f (index i) ≫ q) (a i) s (chart D p i))
    (k : ∀ i j, pullback (U.f (index i)) (U.f (index j)) ⟶ D.V (i, j))
    (hk : ∀ i j, IsPullback (pullback.fst (U.f (index i)) (U.f (index j)) ≫
        U.f (index i) ≫ q) (k i j) s (pair D p i j))
    (h₁ : ∀ i j, k i j ≫ left D i j =
      pullback.fst (U.f (index i)) (U.f (index j)) ≫ a i)
    (h₂ : ∀ i j, k i j ≫ right D i j =
      pullback.snd (U.f (index i)) (U.f (index j)) ≫ a j) :
    ∃ E : X ≅ pullback s p, E.hom ≫ pullback.fst s p = q ∧
      ∀ i, U.f (index i) ≫ E.hom =
        (ha i).isoPullback.hom ≫ actualScalarGluedAtlasChart s D p i := by
  let b := actualScalarGluedAtlasChart s D p
  let e (i : D.J) := (ha i).isoPullback
  let F (i j : D.J) := actualScalarGluedAtlasPair_isPullback s D p i j
  let jIso (i j : D.J) := (hk i j).isoPullback ≪≫ (F i j).isoPullback
  have H₁ (i j : D.J) : (jIso i j).hom ≫ pullback.fst (b i) (b j) =
      pullback.fst (U.f (index i)) (U.f (index j)) ≫ (e i).hom := by
    change (hk i j).isoPullback.hom ≫ (F i j).isoPullback.hom ≫
      pullback.fst (b i) (b j) = _
    rw [(F i j).isoPullback_hom_fst]
    apply pullback.hom_ext
    · simp only [e, Category.assoc, actualScalarGluedAtlasPairLeft, actualScalarChartMap_fst,
        (hk i j).isoPullback_hom_fst, (ha i).isoPullback_hom_fst]
    · simp only [e, Category.assoc, actualScalarGluedAtlasPairLeft, actualScalarChartMap_snd,
        (hk i j).isoPullback_hom_snd_assoc, (ha i).isoPullback_hom_snd, h₁]
  have H₂ (i j : D.J) : (jIso i j).hom ≫ pullback.snd (b i) (b j) =
      pullback.snd (U.f (index i)) (U.f (index j)) ≫ (e j).hom := by
    change (hk i j).isoPullback.hom ≫ (F i j).isoPullback.hom ≫
      pullback.snd (b i) (b j) = _
    rw [(F i j).isoPullback_hom_snd]
    apply pullback.hom_ext
    · simp only [e, Category.assoc, actualScalarGluedAtlasPairRight, actualScalarChartMap_fst,
        (ha j).isoPullback_hom_fst, pullback.condition_assoc]
      simpa only [pullback.condition_assoc] using (hk i j).isoPullback_hom_fst
    · simp only [e, Category.assoc, actualScalarGluedAtlasPairRight, actualScalarChartMap_snd,
        (hk i j).isoPullback_hom_snd_assoc, (ha j).isoPullback_hom_snd, h₂]
  have cover (x : X) : ∃ i, x ∈ Set.range (U.f (index i)) := by
    obtain ⟨i, z, rfl⟩ := U.exists_eq x
    obtain ⟨j, rfl⟩ := index.surjective i
    exact ⟨j, z, rfl⟩
  obtain ⟨E, hE⟩ := exists_actualOpenCoverIso_of_pairwise
    (fun i ↦ U.f (index i)) b cover (actualScalarGluedAtlasChart_covers s D p) e jIso H₁ H₂
  refine ⟨E, ?_, hE⟩
  apply U.hom_ext
  intro i
  obtain ⟨j, rfl⟩ := index.surjective i
  rw [← Category.assoc, hE, Category.assoc]
  rw [show actualScalarGluedAtlasChart s D p j ≫ pullback.fst s p =
    pullback.fst s (chart D p j) from actualScalarChartMap_fst s _ _ _ _]
  exact (ha j).isoPullback_hom_fst

end WP.AlgebraicGeometry.MarkedCurves
