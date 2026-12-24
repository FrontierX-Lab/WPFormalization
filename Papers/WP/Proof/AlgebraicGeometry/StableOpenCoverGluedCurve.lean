import Papers.WP.Proof.AlgebraicGeometry.StableMarkedOpenDescent

/-! Effective gluing of the underlying actual schemes and their ordered
sections on a Zariski open cover. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} (D : Scheme.GlueData.{0}) {U : D.J → Scheme.{0}}
  (a : ∀ i, U i ⟶ S) (p : ∀ i, D.U i ⟶ U i)
  (hOver : ∀ i j, D.f i j ≫ p i ≫ a i = (D.t i j ≫ D.f j i) ≫ p j ≫ a j)

include hOver in
/-- The actual projection of the glued total scheme, determined on its
original open family charts. -/
def gluedCurveProjection : D.glued ⟶ S := by
  fapply Multicoequalizer.desc
  · exact fun i => p i ≫ a i
  rintro ⟨i,j⟩
  exact hOver i j

@[simp, reassoc]
theorem gluedCurveProjection_chart (i : D.J) :
    D.ι i ≫ gluedCurveProjection D a p hOver = p i ≫ a i :=
  Multicoequalizer.π_desc _ _ _ _ _

variable [∀ i, IsOpenImmersion (a i)]

set_option maxHeartbeats 1000000 in
-- The range equality reads the true overlap using the original gluing relation.
/-- Each original family chart forms the actual Cartesian pullback of the
glued projection over its base chart. -/
theorem gluedCurveProjection_isPullback
    (hOverlap : ∀ i j, (p i ≫ a i) ⁻¹ᵁ (a j).opensRange = (D.f i j).opensRange) (i : D.J) :
    IsPullback (p i) (D.ι i) (a i) (gluedCurveProjection D a p hOver) := by
  apply IsOpenImmersion.isPullback _ _ _ _ (gluedCurveProjection_chart D a p hOver i)
  apply SetLike.ext'
  ext x
  constructor
  · intro hx
    obtain ⟨j,z,rfl⟩ := D.ι_jointly_surjective x
    have hz : z ∈ (p j ≫ a j) ⁻¹ᵁ (a i).opensRange := by
      change a j (p j z) ∈ (a i).opensRange
      have eq := congrArg (fun f : D.U j ⟶ S => f z) (gluedCurveProjection_chart D a p hOver j)
      simp only [Scheme.Hom.comp_apply] at eq
      rw [← eq]
      exact hx
    rw [hOverlap j i] at hz
    obtain ⟨w, hw⟩ := (show z ∈ Set.range (D.f j i) from hz)
    refine ⟨(D.t j i ≫ D.f i j) w, ?_⟩
    have eq := congrArg (fun f : D.V (j,i) ⟶ D.glued => f w) (D.glue_condition j i)
    simpa only [Scheme.Hom.comp_apply, hw] using eq
  · rintro ⟨z,rfl⟩
    change gluedCurveProjection D a p hOver (D.ι i z) ∈ (a i).opensRange
    have eq := congrArg (fun f : D.U i ⟶ S => f z) (gluedCurveProjection_chart D a p hOver i)
    simp only [Scheme.Hom.comp_apply] at eq
    rw [eq]
    exact ⟨p i z,rfl⟩

variable {n : ℕ}

def gluedCurveBaseOpenCover (hCover : ∀ x, ∃ i y, a i y = x) : S.OpenCover :=
  Scheme.Cover.mkOfCovers D.J U a hCover (fun i => (inferInstance : IsOpenImmersion (a i)))

/-- Sections glue in their given order as morphisms over the original base. -/
def gluedCurveMarks (hCover : ∀ x, ∃ i y, a i y = x)
    (s : ∀ i, Fin n → (U i ⟶ D.U i))
    (hMarks : ∀ i j k, pullback.fst (a i) (a j) ≫ s i k ≫ D.ι i =
      pullback.snd (a i) (a j) ≫ s j k ≫ D.ι j) :
    Fin n → (S ⟶ D.glued) :=
  fun k => (gluedCurveBaseOpenCover D a hCover).glueMorphisms (fun i => s i k ≫ D.ι i)
    (fun i j => hMarks i j k)

@[simp, reassoc]
theorem gluedCurveMarks_chart (hCover : ∀ x, ∃ i y, a i y = x)
    (s : ∀ i, Fin n → (U i ⟶ D.U i))
    (hMarks : ∀ i j k, pullback.fst (a i) (a j) ≫ s i k ≫ D.ι i =
      pullback.snd (a i) (a j) ≫ s j k ≫ D.ι j) (i : D.J) (k : Fin n) :
    a i ≫ gluedCurveMarks D a hCover s hMarks k = s i k ≫ D.ι i :=
  (gluedCurveBaseOpenCover D a hCover).ι_glueMorphisms _ _ i

theorem gluedCurveMarks_section (hCover : ∀ x, ∃ i y, a i y = x)
    (s : ∀ i, Fin n → (U i ⟶ D.U i)) (hs : ∀ i k, s i k ≫ p i = 𝟙 _)
    (hMarks : ∀ i j k, pullback.fst (a i) (a j) ≫ s i k ≫ D.ι i =
      pullback.snd (a i) (a j) ≫ s j k ≫ D.ι j) (k : Fin n) :
    gluedCurveMarks D a hCover s hMarks k ≫ gluedCurveProjection D a p hOver = 𝟙 _ := by
  apply (gluedCurveBaseOpenCover D a hCover).hom_ext
  intro i
  change a i ≫ _ = a i ≫ 𝟙 S
  rw [← Category.assoc, gluedCurveMarks_chart, Category.assoc, gluedCurveProjection_chart,
    ← Category.assoc, hs, Category.id_comp, Category.comp_id]

end WP.AlgebraicGeometry.MarkedCurves
