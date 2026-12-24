import Papers.WP.Proof.AlgebraicGeometry.ActualUnitSectionGeneratorCover
import Papers.WP.Proof.Geometry.RelativeProjectiveLineStandardMark

/-! A normalized lift of the complementary original Cartier section gives
the genuine three-mark-preserving relative projective-line morphism. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.SectionConormal WP.Geometry.RelativeP1 WP.Geometry.GroundSections

namespace WP.AlgebraicGeometry.MarkedCurves

local notation "pull" => actualMarkedLinePullSection

variable {R : Type} [CommRing R] (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) 0 3)
private abbrev X := F.prestable.curve
private abbrev q := F.prestable.projection
private abbrev σ := F.prestable.marks
private abbrev M := actualSingleMarkDivisorLine F 2
private abbrev t₀ := actualSingleMarkDivisorSection F 2

private theorem finiteMarkRange_disjoint (i : Fin 3) (hi : i ≠ 2) :
    Disjoint (Set.range (σ F i)) (Set.range (σ F 2)) := F.prestable.disjoint hi

private theorem finiteMarkRatio_frame (i : Fin 3) (hi : i ≠ 2) :
    IsIso (pull (σ F i) (t₀ F)) := by
  let : IsIso ((Scheme.Modules.pullback (σ F i)).map (t₀ F)) :=
    actualSingleMarkDivisorSection_pullback_isIso_off_range F 2 (σ F i)
      (finiteMarkRange_disjoint F i hi)
  dsimp only [actualMarkedLinePullSection]
  infer_instance

private theorem mark_frame_local (x : X F) :
    ∃ U : (X F).Opens, x ∈ U ∧
      Nonempty (((Scheme.Modules.pullback U.ι).obj (M F)) ≅ unit U.toScheme) := by
  obtain ⟨U, hx, ⟨e⟩⟩ := actualSingleMarkDivisorLine_locallyTrivial_over_any_base F 2 x
  exact ⟨U.val, hx, ⟨((Scheme.Modules.restrictFunctorIsoPullback U.val.ι).app (M F)).symm ≪≫ e⟩⟩

private theorem mark_chart_range {i : Fin 3} (hi : i ≠ 2)
    [IsClosedImmersion (σ F 2)] : Set.range (σ F i) ⊆ actualSectionComplement (σ F 2) := by
  intro x hx
  exact fun h => Set.disjoint_left.mp (finiteMarkRange_disjoint F i hi) hx h

private theorem ratio_congr {Y : Scheme.{0}} {M : Y.Modules}
    {a b : Spec (CommRingCat.of R) ⟶ Y} (h : a = b) (t₀ t₁ : unit Y ⟶ M)
    [IsIso (pull a t₀)] [IsIso (pull b t₀)] :
    actualMarkedLineRatio t₀ a t₁ = actualMarkedLineRatio t₀ b t₁ := by
  subst b
  rfl

set_option maxHeartbeats 1600000 in
-- The construction uses the literal original third divisor and the same three marked maps.
/-- An original complementary section with normalized finite ratios and
a generator at the third mark gives the original three-mark-preserving
morphism to the relative projective line. -/
theorem exists_actualTrinion_markedRelativeLineMorphism_of_normalizedSection
    (K : Type) [Field K] (ρ : Polynomial K →+* R) (t : unit (X F) ⟶ M F)
    [IsIso (pull (σ F 2) t)]
    (h₀ : letI := finiteMarkRatio_frame F 0 (by decide); actualMarkedLineRatio (t₀ F) (σ F 0) t = 0)
    (h₁ : letI := finiteMarkRatio_frame F 1 (by decide)
      actualMarkedLineRatio (t₀ F) (σ F 1) t = 1) :
    ∃ a : X F ⟶ Line K R ρ, a ≫ toBase K R ρ = q F ∧
      ∀ i, σ F i ≫ a = originalRelativeMark K (basePoint K R ρ) i := by
  let : IsClosedImmersion (σ F 2) := stableMarked_section_isClosedImmersion F 2
  let A := actualSectionComplement (σ F 2)
  obtain ⟨B, hB, hIsoB⟩ := exists_actualUnitSection_generator_open_containing_image
    (σ F 2) t (mark_frame_local F)
  let U : Bool → (X F).Opens := fun b => if b then B else A
  let s : Bool → (unit (X F) ⟶ M F) := fun b => if b then t else t₀ F
  have hCover : U false ⊔ U true = ⊤ := by
    apply top_unique
    intro x _
    change x ∈ A ⊔ B
    by_cases hx : x ∈ Set.range (σ F 2)
    · exact Or.inr (hB hx)
    · exact Or.inl hx
  have hA : IsIso (pull A.ι (t₀ F)) := by
    let : IsIso ((Scheme.Modules.pullback A.ι).map (t₀ F)) :=
      actualSingleMarkDivisorSection_pullback_isIso_off_range F 2 A.ι (by
        rw [Scheme.Opens.range_ι]
        exact Set.disjoint_left.mpr (fun _ hx hs => hx hs))
    dsimp only [actualMarkedLinePullSection]
    infer_instance
  have hFrame (b : Bool) : IsIso (pull (U b).ι (s b)) := by
    cases b
    · exact hA
    · exact hIsoB
  let j (b : Bool) := @asIso _ _ _ _ (pull (U b).ι (s b)) (hFrame b)
  obtain ⟨a, ha, _⟩ := existsUnique_relativeMorphism_of_generatingSections K R ρ
    (q F) U hCover s j (fun _ => rfl)
  refine ⟨a, ha.1, ?_⟩
  let b (i : Fin 3) : Bool := decide (i = 2)
  have hRanges (i : Fin 3) : Set.range (σ F i) ⊆ Set.range ((U (b i)).ι) := by
    rw [Scheme.Opens.range_ι]
    by_cases hi : i = 2
    · subst i
      exact hB
    · simp only [b, U, decide_eq_false_iff_not.mpr hi, Bool.false_eq_true, ite_false]
      exact mark_chart_range F hi
  have hM (i : Fin 3) : IsIso (pull (σ F i) (s (b i))) := by
    by_cases hi : i = 2
    · subst i
      change IsIso (pull (σ F 2) t)
      infer_instance
    · simp only [b, s, decide_eq_false_iff_not.mpr hi, Bool.false_eq_true, ite_false]
      exact finiteMarkRatio_frame F i hi
  intro i
  let l := IsOpenImmersion.lift (U (b i)).ι (σ F i) (hRanges i)
  have hl : l ≫ (U (b i)).ι = σ F i := IsOpenImmersion.lift_fac _ _ _
  have hg : (l ≫ (U (b i)).ι) ≫ q F = 𝟙 _ := hl ▸ F.prestable.section_eq i
  let : IsIso (pull (U (b i)).ι (s (b i))) := hFrame (b i)
  let : IsIso (pull (l ≫ (U (b i)).ι) (s (b i))) := hl ▸ hM i
  have hChart := ha.2 (b i)
  change (U (b i)).ι ≫ a = sectionMorphism ((U (b i)).ι ≫ q F)
    (unitCoefficient (pull (U (b i)).ι (s (!(b i))) ≫ inv (pull (U (b i)).ι (s (b i))))) ≫
      polynomialChart K R ρ (b i) at hChart
  have hm := actualRelativeLineMorphism_mark_of_chart ρ (q F) l hg (s (b i)) (s (!(b i))) a (b i)
    hChart
  let : IsIso (pull (σ F i) (s (b i))) := hM i
  have hm' := (congrArg (fun f => f ≫ a) hl).symm.trans hm
  rw [ratio_congr hl] at hm'
  rw [originalRelativeMark_charts, hm']
  fin_cases i
  · exact congrArg (chartMark K R ρ false) h₀
  · exact congrArg (chartMark K R ρ false) h₁
  · have hZero : pull (σ F 2) (t₀ F) = 0 := by
      unfold actualMarkedLinePullSection
      rw [actualSingleMarkDivisorSection_pullback_along_mark_zero, comp_zero]
    congr 1
    change actualMarkedLineRatio t (σ F 2) (t₀ F) = 0
    rw [actualMarkedLineRatio, hZero, zero_comp]
    exact map_zero _

/-- A complementary original section whose finite mark ratios differ by
a unit already furnishes the whole genuine three-marked projective-line map. -/
theorem exists_actualTrinion_markedRelativeLineMorphism_of_complementarySection
    (K : Type) [Field K] (ρ : Polynomial K →+* R) (t : unit (X F) ⟶ M F)
    [IsIso (pull (σ F 2) t)]
    (h : letI := finiteMarkRatio_frame F 0 (by decide)
      letI := finiteMarkRatio_frame F 1 (by decide)
      IsUnit (actualMarkedLineRatio (t₀ F) (σ F 1) t -
        actualMarkedLineRatio (t₀ F) (σ F 0) t)) :
    ∃ a : X F ⟶ Line K R ρ, a ≫ toBase K R ρ = q F ∧
      ∀ i, σ F i ≫ a = originalRelativeMark K (basePoint K R ρ) i := by
  let : IsIso (pull (σ F 0) (t₀ F)) := finiteMarkRatio_frame F 0 (by decide)
  let : IsIso (pull (σ F 1) (t₀ F)) := finiteMarkRatio_frame F 1 (by decide)
  have hZero : pull (σ F 2) (t₀ F) = 0 := by
    unfold actualMarkedLinePullSection
    rw [actualSingleMarkDivisorSection_pullback_along_mark_zero, comp_zero]
  obtain ⟨u, h₀, h₁, hIso⟩ := exists_actualMarkedLineSection_normalized (q F) (t₀ F)
    (σ F 0) (σ F 1) (σ F 2) (F.prestable.section_eq 0) (F.prestable.section_eq 1)
    (F.prestable.section_eq 2) t hZero h
  exact exists_actualTrinion_markedRelativeLineMorphism_of_normalizedSection F K ρ u h₀ h₁

set_option maxHeartbeats 1600000 in
-- The construction uses the literal original third divisor and the same three marked maps.
/-- Retain the literal original finite-chart formula of the actual
normalized three-marked trinion morphism. -/
theorem exists_actualTrinion_markedRelativeLineMorphism_with_finiteChart
    (K : Type) [Field K] (ρ : Polynomial K →+* R) (t : unit (X F) ⟶ M F)
    [IsIso (pull (σ F 2) t)]
    (h₀ : letI := finiteMarkRatio_frame F 0 (by decide); actualMarkedLineRatio (t₀ F) (σ F 0) t = 0)
    (h₁ : letI := finiteMarkRatio_frame F 1 (by decide)
      actualMarkedLineRatio (t₀ F) (σ F 1) t = 1) :
    letI := stableMarked_section_isClosedImmersion F 2
    let A := actualSectionComplement (σ F 2)
    ∃ a : X F ⟶ Line K R ρ, a ≫ toBase K R ρ = q F ∧
      (∀ i, σ F i ≫ a = originalRelativeMark K (basePoint K R ρ) i) ∧
      ∃ _ : IsIso (pull A.ι (t₀ F)),
        A.ι ≫ a = sectionMorphism (A.ι ≫ q F)
          (unitCoefficient (pull A.ι t ≫ inv (pull A.ι (t₀ F)))) ≫
            polynomialChart K R ρ false := by
  let : IsClosedImmersion (σ F 2) := stableMarked_section_isClosedImmersion F 2
  let A := actualSectionComplement (σ F 2)
  obtain ⟨B, hB, hIsoB⟩ := exists_actualUnitSection_generator_open_containing_image
    (σ F 2) t (mark_frame_local F)
  let U : Bool → (X F).Opens := fun b => if b then B else A
  let s : Bool → (unit (X F) ⟶ M F) := fun b => if b then t else t₀ F
  have hCover : U false ⊔ U true = ⊤ := by
    apply top_unique
    intro x _
    change x ∈ A ⊔ B
    by_cases hx : x ∈ Set.range (σ F 2)
    · exact Or.inr (hB hx)
    · exact Or.inl hx
  have hA : IsIso (pull A.ι (t₀ F)) := by
    let : IsIso ((Scheme.Modules.pullback A.ι).map (t₀ F)) :=
      actualSingleMarkDivisorSection_pullback_isIso_off_range F 2 A.ι (by
        rw [Scheme.Opens.range_ι]
        exact Set.disjoint_left.mpr (fun _ hx hs => hx hs))
    dsimp only [actualMarkedLinePullSection]
    infer_instance
  have hFrame (b : Bool) : IsIso (pull (U b).ι (s b)) := by
    cases b
    · exact hA
    · exact hIsoB
  let j (b : Bool) := @asIso _ _ _ _ (pull (U b).ι (s b)) (hFrame b)
  obtain ⟨a, ha, _⟩ := existsUnique_relativeMorphism_of_generatingSections K R ρ
    (q F) U hCover s j (fun _ => rfl)
  refine ⟨a,ha.1,?_,hA,?_⟩
  swap
  · exact ha.2 false
  let b (i : Fin 3) : Bool := decide (i = 2)
  have hRanges (i : Fin 3) : Set.range (σ F i) ⊆ Set.range ((U (b i)).ι) := by
    rw [Scheme.Opens.range_ι]
    by_cases hi : i = 2
    · subst i
      exact hB
    · simp only [b, U, decide_eq_false_iff_not.mpr hi, Bool.false_eq_true, ite_false]
      exact mark_chart_range F hi
  have hM (i : Fin 3) : IsIso (pull (σ F i) (s (b i))) := by
    by_cases hi : i = 2
    · subst i
      change IsIso (pull (σ F 2) t)
      infer_instance
    · simp only [b, s, decide_eq_false_iff_not.mpr hi, Bool.false_eq_true, ite_false]
      exact finiteMarkRatio_frame F i hi
  intro i
  let l := IsOpenImmersion.lift (U (b i)).ι (σ F i) (hRanges i)
  have hl : l ≫ (U (b i)).ι = σ F i := IsOpenImmersion.lift_fac _ _ _
  have hg : (l ≫ (U (b i)).ι) ≫ q F = 𝟙 _ := hl ▸ F.prestable.section_eq i
  let : IsIso (pull (U (b i)).ι (s (b i))) := hFrame (b i)
  let : IsIso (pull (l ≫ (U (b i)).ι) (s (b i))) := hl ▸ hM i
  have hChart := ha.2 (b i)
  change (U (b i)).ι ≫ a = sectionMorphism ((U (b i)).ι ≫ q F)
    (unitCoefficient (pull (U (b i)).ι (s (!(b i))) ≫ inv (pull (U (b i)).ι (s (b i))))) ≫
      polynomialChart K R ρ (b i) at hChart
  have hm := actualRelativeLineMorphism_mark_of_chart ρ (q F) l hg (s (b i)) (s (!(b i))) a (b i)
    hChart
  let : IsIso (pull (σ F i) (s (b i))) := hM i
  have hm' := (congrArg (fun f => f ≫ a) hl).symm.trans hm
  rw [ratio_congr hl] at hm'
  rw [originalRelativeMark_charts, hm']
  fin_cases i
  · exact congrArg (chartMark K R ρ false) h₀
  · exact congrArg (chartMark K R ρ false) h₁
  · have hZero : pull (σ F 2) (t₀ F) = 0 := by
      unfold actualMarkedLinePullSection
      rw [actualSingleMarkDivisorSection_pullback_along_mark_zero, comp_zero]
    congr 1
    change actualMarkedLineRatio t (σ F 2) (t₀ F) = 0
    rw [actualMarkedLineRatio, hZero, zero_comp]
    exact map_zero _

end WP.AlgebraicGeometry.MarkedCurves
