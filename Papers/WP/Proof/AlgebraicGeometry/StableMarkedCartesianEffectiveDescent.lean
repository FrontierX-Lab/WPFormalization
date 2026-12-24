import Papers.WP.Proof.AlgebraicGeometry.StableMarkedCartesianOverlapData

/-! Effective Zariski gluing from the actual pairwise identifications
of the Cartesian restrictions of local stable marked curves. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} {g n : ℕ} (𝒰 : S.OpenCover)
  (F : ∀ i, StableMarkedCurveFamily (𝒰.X i) g n)

private abbrev chartFamilyProjection (i : 𝒰.I₀) :
    (F i).prestable.curve ⟶ 𝒰.X i := (F i).prestable.projection

/-- The given local mark on the actual Cartesian overlap. -/
def chartOverlapMark (i j : 𝒰.I₀) (k : Fin n) :
    pullback (𝒰.f i) (𝒰.f j) ⟶ chartOverlap 𝒰 (chartFamilyProjection 𝒰 F) i j :=
  pullback.lift (pullback.fst (𝒰.f i) (𝒰.f j) ≫ (F i).prestable.marks k)
    (pullback.snd (𝒰.f i) (𝒰.f j)) (by rw [Category.assoc, ← Category.assoc ((F i).prestable.marks k),
      (F i).prestable.section_eq, Category.id_comp, pullback.condition])

@[reassoc, simp]
theorem chartOverlapMark_fst (i j : 𝒰.I₀) (k : Fin n) :
    chartOverlapMark 𝒰 F i j k ≫ chartOverlapFst 𝒰 (chartFamilyProjection 𝒰 F) i j =
      pullback.fst (𝒰.f i) (𝒰.f j) ≫ (F i).prestable.marks k :=
  pullback.lift_fst _ _ _

variable (T : CartesianOverlapTransitions 𝒰 (chartFamilyProjection 𝒰 F))
  (hCocycle : ∀ i j k, T.triple i j k ≫ T.triple j k i ≫ T.triple k i j = 𝟙 _)
  (hMarks : ∀ i j k, chartOverlapMark 𝒰 F i j k ≫ T.map i j =
    (pullbackSymmetry (𝒰.f i) (𝒰.f j)).hom ≫ chartOverlapMark 𝒰 F j i k)

include hMarks in
private theorem marks_gluing_compatible (i j : 𝒰.I₀) (k : Fin n) :
    pullback.fst (𝒰.f i) (𝒰.f j) ≫ (F i).prestable.marks k ≫ (T.glueData hCocycle).ι i =
      pullback.snd (𝒰.f i) (𝒰.f j) ≫ (F j).prestable.marks k ≫ (T.glueData hCocycle).ι j := by
  calc
    _ = chartOverlapMark 𝒰 F i j k ≫ (T.glueData hCocycle).f i j ≫ (T.glueData hCocycle).ι i := by
      change _ = chartOverlapMark 𝒰 F i j k ≫ chartOverlapFst 𝒰 (chartFamilyProjection 𝒰 F) i j ≫ (T.glueData hCocycle).ι i
      rw [chartOverlapMark_fst_assoc]
    _ = chartOverlapMark 𝒰 F i j k ≫ T.map i j ≫ (T.glueData hCocycle).f j i ≫ (T.glueData hCocycle).ι j :=
      congrArg (chartOverlapMark 𝒰 F i j k ≫ ·) ((T.glueData hCocycle).glue_condition i j).symm
    _ = _ := by
      rw [← Category.assoc (chartOverlapMark 𝒰 F i j k), hMarks]
      change (_ ≫ chartOverlapMark 𝒰 F j i k) ≫ chartOverlapFst 𝒰 (chartFamilyProjection 𝒰 F) j i ≫ (T.glueData hCocycle).ι j = _
      rw [Category.assoc, chartOverlapMark_fst_assoc, pullbackSymmetry_hom_comp_fst_assoc]

/-- The given local curves, with their actual transition maps and
cocycle, glue into a stable marked curve over the original base. -/
def cartesianEffectiveDescentFamily : StableMarkedCurveFamily S g n :=
  gluedStableFamily (T.glueData hCocycle) 𝒰.f 𝒰.exists_eq (chartFamilyProjection 𝒰 F) (fun i => (F i).prestable.marks)
    (T.glueData_maps_over hCocycle) (T.glueData_opensRange hCocycle)
    (marks_gluing_compatible 𝒰 F T hCocycle hMarks) F
    (fun i => MarkedFamilyIso.refl ((F i).prestable.projection) ((F i).prestable.marks))

/-- Pulling the assembled family back recovers each local family over its
given original chart by the actual marked isomorphism. -/
def cartesianEffectiveDescentFamily_iso (i : 𝒰.I₀) :
    F i ≅ cartesianStableFamily (cartesianEffectiveDescentFamily 𝒰 F T hCocycle hMarks)
      (𝒰.f i) :=
  gluedStableFamily_cartesianIso (T.glueData hCocycle) 𝒰.f 𝒰.exists_eq (chartFamilyProjection 𝒰 F) (fun i => (F i).prestable.marks)
    (T.glueData_maps_over hCocycle) (T.glueData_opensRange hCocycle)
    (marks_gluing_compatible 𝒰 F T hCocycle hMarks) F
    (fun i => MarkedFamilyIso.refl ((F i).prestable.projection) ((F i).prestable.marks)) i

/-- The recovery maps agree on the actual pair overlap through the
specified transition. This identifies the glued descent data themselves. -/
theorem cartesianEffectiveDescentFamily_overlap (i j : 𝒰.I₀) :
    let q := (cartesianEffectiveDescentFamily 𝒰 F T hCocycle hMarks).prestable.projection
    chartOverlapFst 𝒰 (chartFamilyProjection 𝒰 F) i j ≫
        (cartesianEffectiveDescentFamily_iso 𝒰 F T hCocycle hMarks i).hom.iso.hom ≫
          pullback.fst q (𝒰.f i) =
      T.map i j ≫ chartOverlapFst 𝒰 (chartFamilyProjection 𝒰 F) j i ≫
        (cartesianEffectiveDescentFamily_iso 𝒰 F T hCocycle hMarks j).hom.iso.hom ≫
          pullback.fst q (𝒰.f j) := by
  intro q
  have hf (k : 𝒰.I₀) :
      (cartesianEffectiveDescentFamily_iso 𝒰 F T hCocycle hMarks k).hom.iso.hom ≫
        pullback.fst q (𝒰.f k) = (T.glueData hCocycle).ι k := by
    have h := gluedStableFamily_cartesianIso_fst (T.glueData hCocycle) 𝒰.f 𝒰.exists_eq
      (chartFamilyProjection 𝒰 F) (fun i => (F i).prestable.marks)
      (T.glueData_maps_over hCocycle) (T.glueData_opensRange hCocycle)
      (marks_gluing_compatible 𝒰 F T hCocycle hMarks) F
      (fun i => MarkedFamilyIso.refl ((F i).prestable.projection) ((F i).prestable.marks)) k
    change _ = 𝟙 _ ≫ _ at h
    rw [Category.id_comp] at h
    exact h
  rw [hf i, hf j]
  exact ((T.glueData hCocycle).glue_condition i j).symm

end WP.AlgebraicGeometry.MarkedCurves
