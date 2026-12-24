import Papers.WP.Proof.AlgebraicGeometry.StableOpenCoverFamilyAssembly

/-! Gluing actual stable marked schemes using their actual open overlaps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} {g n : ℕ} (D : Scheme.GlueData.{0})
  {U : D.J → Scheme.{0}} (a : ∀ i, U i ⟶ S) [∀ i, IsOpenImmersion (a i)]
  (hCover : ∀ x, ∃ i y, a i y = x)
  (p : ∀ i, D.U i ⟶ U i) (s : ∀ i, Fin n → (U i ⟶ D.U i))
  (hOver : ∀ i j, D.f i j ≫ p i ≫ a i = (D.t i j ≫ D.f j i) ≫ p j ≫ a j)
  (hOverlap : ∀ i j, (p i ≫ a i) ⁻¹ᵁ (a j).opensRange = (D.f i j).opensRange)
  (hMarks : ∀ i j k, pullback.fst (a i) (a j) ≫ s i k ≫ D.ι i =
      pullback.snd (a i) (a j) ≫ s j k ≫ D.ι j)
  (F : ∀ i, StableMarkedCurveFamily (U i) g n)
  (e : ∀ i, MarkedFamilyIso (F i).prestable.projection (p i) (F i).prestable.marks (s i))

local notation "𝒰" => gluedCurveBaseOpenCover D a hCover
local notation "q" => gluedCurveProjection D a p hOver
local notation "t" => gluedCurveMarks D a hCover s hMarks

include e in
private theorem local_sections (i : D.J) (k : Fin n) : s i k ≫ p i = 𝟙 _ := by
  rw [← (e i).marks k, Category.assoc, (e i).hom_over, (F i).prestable.section_eq]

/-- The open embeddings into the glued curve identify the input stable
families with the exact Cartesian open charts and preserve every mark. -/
def gluedStableFamilyCharts : StableMarkedOpenCharts (g := g) 𝒰 q t where
  family := F
  map i := (e i).iso.hom ≫ D.ι i
  cartesian i := by
    let h := (gluedCurveProjection_isPullback D a p hOver hOverlap i).flip
    exact h.of_iso' (e i).iso (.refl _) (.refl _) (.refl _) (by simp)
      (by simpa using (e i).hom_over) (by simp) (by simp; rfl)
  marks i k := by
    change (F i).prestable.marks k ≫ (e i).iso.hom ≫ D.ι i = a i ≫ t k
    rw [← Category.assoc, (e i).marks, gluedCurveMarks_chart]

/-- The gluing supplies a true stable marked family with the glued total
scheme, original projection and the original ordered section maps. -/
def gluedStableFamily : StableMarkedCurveFamily S g n :=
  (gluedStableFamilyCharts D a hCover p s hOver hOverlap hMarks F e).assembleStable
    (gluedCurveMarks_section D a p hOver hCover s (local_sections D p s F e) hMarks)

/-- The stable family recovers the input actual family over every member
of the original cover through the literal Cartesian pullback. -/
def gluedStableFamily_cartesianIso (i : D.J) :
    F i ≅ cartesianStableFamily (gluedStableFamily D a hCover p s hOver hOverlap hMarks F e)
      (a i) := by
  have hs := gluedCurveMarks_section D a p hOver hCover s (local_sections D p s F e) hMarks
  let h : F i ⟶ cartesianStableFamily
      (gluedStableFamily D a hCover p s hOver hOverlap hMarks F e) (a i) :=
    (gluedStableFamilyCharts D a hCover p s hOver hOverlap hMarks F e).markedIso hs i
  exact asIso h

/-- The recovery isomorphism projects to the given local open embedding
into the actual total scheme. -/
@[reassoc]
theorem gluedStableFamily_cartesianIso_fst (i : D.J) :
    (gluedStableFamily_cartesianIso D a hCover p s hOver hOverlap hMarks F e i).hom.iso.hom ≫
      pullback.fst q (a i) = (e i).iso.hom ≫ D.ι i :=
  ((gluedStableFamilyCharts D a hCover p s hOver hOverlap hMarks F e).cartesian i).isoPullback_hom_fst

end WP.AlgebraicGeometry.MarkedCurves
