import Papers.WP.Proof.AlgebraicGeometry.ActualGradedProjMapHighPieces
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjInheritedNaturality

/-! Projective comparison on the nonvanishing opens. A map surjective only
in high degrees still gives the required morphism on these charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace HomogeneousLocalization
open scoped DirectSum

namespace WP.AlgebraicGeometry

section ProjCharts

variable {R S T A B C : Type} [CommRing R] [CommRing S] [CommRing T]
    [CommRing A] [CommRing B] [CommRing C] [Algebra R A] [Algebra S B] [Algebra T C]
    {G : ℕ → Submodule R A} {H : ℕ → Submodule S B} {J : ℕ → Submodule T C}
    [GradedRing G] [GradedRing H] [GradedRing J]

/-- On each standard open, the given morphism is induced by the indicated
graded homomorphism on homogeneous fractions. -/
def ActualProjOnAway (f : G →+*ᵍ H) (a : Proj H ⟶ Proj G) : Prop :=
  ∀ {d : ℕ} (hd : 0 < d) (s : A) (hs : s ∈ G d),
    Proj.awayι H (f s) (f.map_mem hs) hd ≫ a =
      Spec.map (CommRingCat.ofHom (Away.map f s)) ≫ Proj.awayι G s hs hd

theorem actualProjOnAway_map (f : G →+*ᵍ H)
    (hf : HomogeneousIdeal.irrelevant H ≤ (HomogeneousIdeal.irrelevant G).map f) :
    ActualProjOnAway f (Proj.map f hf) := by
  intro d hd s hs
  exact Proj.awayι_comp_map f hf hd s hs

theorem actualProjOnAway_highPieces (f : G →+*ᵍ H) (N : ℕ)
    (h : ∀ n, N ≤ n → Function.Surjective
      (fun x : G n => (⟨f x, f.map_mem x.property⟩ : H n))) :
    ActualProjOnAway f (gradedProjMapOfHighPieces f N h) := by
  intro d hd s hs
  exact gradedProjMapOfHighPieces_awayι_comp f N h hd hs

theorem ActualProjOnAway.comp {f : G →+*ᵍ H} {g : H →+*ᵍ J}
    {a : Proj H ⟶ Proj G} {b : Proj J ⟶ Proj H}
    (hb : ActualProjOnAway g b) (ha : ActualProjOnAway f a) :
    ActualProjOnAway (g.comp f) (b ≫ a) := by
  intro d hd s hs
  change Proj.awayι J (g (f s)) (g.map_mem (f.map_mem hs)) hd ≫ b ≫ a = _
  rw [← Category.assoc, hb hd (f s) (f.map_mem hs), Category.assoc,
    ha hd s hs, ← Spec.map_comp_assoc, Away.map_comp]
  rfl

end ProjCharts

section AlignedChart

variable {X Y : Scheme.{0}} {ι κ : Type}
  (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))
  (P : κ → Y.Opens) (v : ∀ i j, Γ(Y, P i ⊓ P j))

private abbrev coeff {Z : Scheme.{0}} {I : Type} (W : I → Z.Opens)
    (w : ∀ i j, Γ(Z, W i ⊓ W j)) {d : ℕ} (s : actualZariskiLinePowerSections W w d) :=
  actualZariskiLineSectionRing_gradeInclusion W w d s

private theorem coeff_mem {Z : Scheme.{0}} {I : Type} (W : I → Z.Opens)
    (w : ∀ i j, Γ(Z, W i ⊓ W j)) {d : ℕ} (s : actualZariskiLinePowerSections W w d) :
    coeff W w s ∈ actualZariskiLineSectionRing_grade W w d :=
  ⟨s, rfl⟩

private abbrev chart {Z : Scheme.{0}} {I : Type} (W : I → Z.Opens)
    (w : ∀ i j, Γ(Z, W i ⊓ W j)) {d : ℕ} (s : actualZariskiLinePowerSections W w d) (i : I) :=
  actualZariskiLinePowerSections_chartOpen W w s i

private abbrev chartEval {Z : Scheme.{0}} {I : Type} (W : I → Z.Opens)
    (w : ∀ i j, Γ(Z, W i ⊓ W j)) {d : ℕ} (s : actualZariskiLinePowerSections W w d) (i : I) :=
  actualZariskiLineSectionRing_chartOpenEval W w s i

private theorem evalUnit {Z : Scheme.{0}} {I : Type} (W : I → Z.Opens)
    (w : ∀ i j, Γ(Z, W i ⊓ W j)) {d : ℕ} (s : actualZariskiLinePowerSections W w d) (i : I) :
    IsUnit (chartEval W w s i (coeff W w s)) := by
  unfold chartEval actualZariskiLineSectionRing_chartOpenEval
  rw [RingHom.comp_apply]
  change IsUnit ((Z.presheaf.map (homOfLE (Z.basicOpen_le (f := s.val i))).op).hom
    (actualZariskiLineSectionRing_chart W w i
      (DirectSum.of (actualZariskiLinePowerSections W w) d s)))
  rw [actualZariskiLineSectionRing_chart_of]
  exact Z.toRingedSpace.isUnit_res_basicOpen (s.val i)

private theorem chartMap_denominator {Z : Scheme.{0}} {I : Type} (W : I → Z.Opens)
    (w : ∀ i j, Γ(Z, W i ⊓ W j)) {d : ℕ} (s : actualZariskiLinePowerSections W w d)
    (i : I) (hd : 0 < d) (x : actualZariskiLineSectionRing W w)
    (hx : x = coeff W w s) (hxdeg : x ∈ actualZariskiLineSectionRing_grade W w d) :
    actualZariskiLineSectionProj_chartMap W w s i hd =
      (chart W w s i).toSpecΓ ≫
        Spec.map (CommRingCat.ofHom (actualHomogeneousAwayEvaluation
          (G := actualZariskiLineSectionRing_grade W w)
          (chartEval W w s i) x (hx.symm ▸ evalUnit W w s i))) ≫
        Proj.awayι (actualZariskiLineSectionRing_grade W w) x hxdeg hd := by
  subst x
  rfl

local notation "A" => actualZariskiLineSectionRing O u
local notation "B" => actualZariskiLineSectionRing P v
local notation "𝒢" => actualZariskiLineSectionRing_grade O u
local notation "𝒣" => actualZariskiLineSectionRing_grade P v

set_option maxHeartbeats 700000 in
-- Both chart maps use the same actual homogeneous denominator after transport.
/-- An aligned original chart computes the naturality of the actual
section Proj morphism by true homogeneous fraction evaluation. -/
private theorem chartOnAway
    (f : Y ⟶ X) (φ : 𝒢 →+*ᵍ 𝒣)
    (b : Proj 𝒣 ⟶ Proj 𝒢) (hb : ActualProjOnAway φ b)
    {d : ℕ} (hd : 0 < d) (s : actualZariskiLinePowerSections O u d)
    (t : actualZariskiLinePowerSections P v d) (ht : φ (coeff O u s) = coeff P v t)
    (i : ι) (j : κ) (hD : chart P v t j ≤ f ⁻¹ᵁ chart O u s i)
    (hEval : ∀ (n : ℕ) (x : A), x ∈ 𝒢 n →
      chartEval P v t j (φ x) = f.appLE _ _ hD (chartEval O u s i x)) :
    actualZariskiLineSectionProj_chartMap P v t j hd ≫ b =
      f.resLE _ _ hD ≫ actualZariskiLineSectionProj_chartMap O u s i hd := by
  let z := coeff O u s
  let D₀ := chart O u s i
  let D₁ := chart P v t j
  let a := f.appLE D₀ D₁ hD
  let r := chartEval O u s i
  let r' := chartEval P v t j
  let ha : z ∈ 𝒢 d := coeff_mem O u s
  let hz : IsUnit (r z) := evalUnit O u s i
  let hz' : IsUnit (r' (φ z)) := ht.symm ▸ evalUnit P v t j
  let E := actualHomogeneousAwayEvaluation (G := 𝒢) r z hz
  let E' := actualHomogeneousAwayEvaluation (G := 𝒣) r' (φ z) hz'
  have hEq : E'.comp (Away.map φ z) = a.hom.comp E :=
    actualHomogeneousAwayEvaluation_natural φ r r' a.hom z ha hz hEval
  rw [chartMap_denominator P v t j hd (φ z) ht (φ.map_mem ha),
    chartMap_denominator O u s i hd z rfl ha]
  change (D₁.toSpecΓ ≫ Spec.map (CommRingCat.ofHom E') ≫
      Proj.awayι _ (φ z) (φ.map_mem ha) hd) ≫ b =
    f.resLE D₀ D₁ hD ≫ D₀.toSpecΓ ≫ Spec.map (CommRingCat.ofHom E) ≫ Proj.awayι _ z ha hd
  simp only [Category.assoc]
  rw [hb hd z ha, ← Scheme.Opens.toSpecΓ_SpecMap_appLE_assoc f D₀ D₁ hD,
    ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
  apply congrArg (fun g => D₁.toSpecΓ ≫ Spec.map g ≫ Proj.awayι _ z ha hd)
  exact CommRingCat.hom_ext hEq

end AlignedChart

variable {X Y : Scheme.{0}} {ι : Type}
  (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j)) (f : Y ⟶ X)

private abbrev P (i : ι) := f ⁻¹ᵁ O i
private abbrev v := actualZariskiGluedLine_restrictTransition O u f
private abbrev g := actualZariskiLineSectionRing_grade O u
private abbrev h := actualZariskiLineSectionRing_grade (P O f) (v O u f)
private abbrev T (d : ℕ) := actualZariskiLinePowerSections_pullback O u f d

private abbrev D (d : ℕ) (s : actualZariskiLinePowerSections O u d) (i : ι) :=
  actualZariskiLinePowerSections_chartOpen O u s i

private abbrev E (d : ℕ) (s : actualZariskiLinePowerSections O u d) (i : ι) :=
  actualZariskiLinePowerSections_chartOpen (P O f) (v O u f) (T O u f d s) i

private theorem chartOpen_eq (d : ℕ) (s : actualZariskiLinePowerSections O u d) (i : ι) :
    E O u f d s i = f ⁻¹ᵁ D O u d s i := by
  change Y.basicOpen (f.app ((⊤ : X.Opens) ⊓ O i) (s.val i)) = f ⁻¹ᵁ X.basicOpen (s.val i)
  exact (Scheme.preimage_basicOpen f (s.val i)).symm

private theorem chartEval_pullback
    (d : ℕ) (s : actualZariskiLinePowerSections O u d) (i : ι) (n : ℕ)
    (x : actualZariskiLineSectionRing O u) (hx : x ∈ g O u n) :
    actualZariskiLineSectionRing_chartOpenEval (P O f) (v O u f) (T O u f d s) i
        (actualZariskiLineSectionRing_gradedPullback O u f x) =
      f.appLE _ _ (chartOpen_eq O u f d s i).le
        (actualZariskiLineSectionRing_chartOpenEval O u s i x) := by
  obtain ⟨b, rfl⟩ := hx
  let D₀ := D O u d s i
  let D₁ := E O u f d s i
  let W := (⊤ : X.Opens) ⊓ O i
  let t := T O u f d s
  let e₀ : D₀ ≤ W := X.basicOpen_le (f := s.val i)
  let e₁ : D₁ ≤ f ⁻¹ᵁ W := Y.basicOpen_le (f := t.val i)
  let e : D₁ ≤ f ⁻¹ᵁ D₀ := (chartOpen_eq O u f d s i).le
  have hApp : (X.presheaf.map (homOfLE e₀).op) ≫ f.appLE D₀ D₁ e =
      f.app W ≫ Y.presheaf.map (homOfLE e₁).op := by
    rw [f.map_appLE, f.app_eq_appLE, f.appLE_map]
  change actualZariskiLineSectionRing_chartOpenEval (P O f) (v O u f) t i
      (actualZariskiLineSectionRing_pullback O u f
        (DirectSum.of (actualZariskiLinePowerSections O u) n b)) =
    f.appLE D₀ D₁ e (actualZariskiLineSectionRing_chartOpenEval O u s i
      (DirectSum.of (actualZariskiLinePowerSections O u) n b))
  rw [actualZariskiLineSectionRing_pullback_of]
  unfold actualZariskiLineSectionRing_chartOpenEval
  rw [RingHom.comp_apply, actualZariskiLineSectionRing_chart_of,
    RingHom.comp_apply, actualZariskiLineSectionRing_chart_of]
  exact (ConcreteCategory.congr_hom hApp (b.val i)).symm

/-- The actual comparison to the inherited section Proj is natural
along the original morphism of schemes. -/
theorem actualZariskiLineSectionProj_comparison_onAway
    (b : Proj (h O u f) ⟶ Proj (g O u))
    (hb : ActualProjOnAway (actualZariskiLineSectionRing_gradedPullback O u f) b)
    (hu : ∀ i j, IsUnit (u i j)) (hO : actualZariskiLineSectionProj_hasPositiveCover O u) :
    actualZariskiLineSectionProj_comparison (P O f) (v O u f)
        (fun i j => (hu i j).map (f.app (O i ⊓ O j)).hom)
        (actualZariskiLineSectionProj_hasPositiveCover_pullback O u f hO) ≫
      b =
    f ≫ actualZariskiLineSectionProj_comparison O u hu hO := by
  have hCover (y : Y) :
      ∃ (d : ℕ) (_ : 0 < d) (s : actualZariskiLinePowerSections O u d) (i : ι),
        y ∈ E O u f d s i := by
    obtain ⟨d, hd, s, i, hy⟩ := hO (f y)
    exact ⟨d, hd, s, i, (chartOpen_eq O u f d s i).ge hy⟩
  apply actualZariskiLineSectionProj_hom_ext_of_pulledCover
    (P O f) (v O u f) (A := actualZariskiLinePowerSections O u)
    (fun d s => T O u f d s) hCover
  intro d hd s i
  let t := T O u f d s
  have e := chartOnAway O u (P O f) (v O u f) f
    (actualZariskiLineSectionRing_gradedPullback O u f) b hb hd s t
    (actualZariskiLineSectionRing_pullback_of O u f d s) i i
    (chartOpen_eq O u f d s i).le (chartEval_pullback O u f d s i)
  rw [← Category.assoc, actualZariskiLineSectionProj_comparison_chart (P O f) (v O u f)
      _ _ t i hd, e, ← actualZariskiLineSectionProj_comparison_chart O u hu hO s i hd,
    ← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc]

end WP.AlgebraicGeometry
