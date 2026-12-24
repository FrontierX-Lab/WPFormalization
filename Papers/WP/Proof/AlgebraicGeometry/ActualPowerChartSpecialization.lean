import Papers.WP.Proof.AlgebraicGeometry.ActualGradedChartMorphism
import Papers.WP.Proof.AlgebraicGeometry.ActualPowerChartOverlap
import Papers.WP.Proof.AlgebraicGeometry.GradedProjScalarPullback

/-! A map described by a single linear system agrees on any test
with the graded maps inducing the same action on that system. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory HomogeneousLocalization

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R T S A B D I : Type} [CommRing R] [CommRing T] [CommRing S]
    [CommRing A] [Algebra R A] [CommRing B] [Algebra T B] [CommRing D] [Algebra S D]
    {G : ℕ → Submodule R A} [GradedAlgebra G] {H : ℕ → Submodule T B} [GradedAlgebra H]
    {J : ℕ → Submodule S D} [GradedAlgebra J] {d : ℕ}

private abbrev sc (G : ℕ → Submodule R A) [GradedAlgebra G] (s : A) :=
  (fromZeroRingHom G (Submonoid.powers s)).comp (algebraMap R (G 0))

private abbrev inc (x : G d) (hd : 0 < d) := Proj.awayι G x.val x.property hd

/-- A chart formula which only specifies numerators in the chosen degree. -/
def actualPowerChartFormula (hd : 0 < d) (ρ : R →+* T) (s : I → G d)
    (v : G d → H d) (p : Proj H ⟶ Proj G) : Prop :=
  ∀ i, ∃ f : Away G (s i).val →+* Away H (v (s i)).val,
    f.comp (sc G (s i).val) = (sc H (v (s i)).val).comp ρ ∧
    (∀ x, f (actualPowerRatio (s i).property x) =
      actualPowerRatio (v (s i)).property (v x)) ∧
    inc (v (s i)) hd ≫ p = Spec.map (CommRingCat.ofHom f) ≫ inc (s i) hd

private theorem byCharts {Y : Scheme.{0}} (hd : 0 < d) (w : I → G d)
    (hcov : ∀ x : Proj G, ∃ i, x ∈ Proj.basicOpen G (w i).val)
    (a b : Proj G ⟶ Y) (h : ∀ i, inc (w i) hd ≫ a = inc (w i) hd ≫ b) : a = b := by
  have c (y : Proj G) : ∃ i, y ∈ Set.range (inc (w i) hd) := by
    obtain ⟨i, hi⟩ := hcov y
    refine ⟨i, ?_⟩
    change y ∈ (Proj.awayι G _ (w i).property hd).opensRange
    rwa [Proj.opensRange_awayι]
  let U : (Proj G).OpenCover := Scheme.Cover.mkOfCovers I
    (fun i => Spec (CommRingCat.of (Away G (w i).val))) (fun i => inc (w i) hd)
    c (fun _ => inferInstance)
  exact U.hom_ext a b h

private theorem over (hd : 0 < d) (x : G d) :
    inc x hd ≫ gradedProjToCoefficients G = Spec.map (CommRingCat.ofHom (sc G x.val)) := by
  rw [inc, gradedProjToCoefficients, ← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
  rfl

variable {hd : 0 < d} {ρ : R →+* T} {s : I → G d} {v : G d → H d}
    {p : Proj H ⟶ Proj G}

/-- The glued map has the prescribed map on the coefficient schemes. -/
theorem actualPowerChartFormula_over (h : actualPowerChartFormula hd ρ s v p)
    (hc : ∀ y : Proj H, ∃ i, y ∈ Proj.basicOpen H (v (s i)).val) :
    p ≫ gradedProjToCoefficients G =
      gradedProjToCoefficients H ≫ Spec.map (CommRingCat.ofHom ρ) := by
  apply byCharts hd (v ∘ s) hc
  intro i
  obtain ⟨f, hf, _, hp⟩ := h i
  rw [Function.comp_apply, ← Category.assoc, hp, Category.assoc, over, ← Category.assoc,
    over, ← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (fun z : R →+* Away H (v (s i)).val => Spec.map (CommRingCat.ofHom z)) hf

private theorem fromGrading (hd : 0 < d) (a : G →+*ᵍ J) (x : G d) (z : J d)
    (hz : a x.val = z.val) (q : Proj J ⟶ Proj G) (hq : ActualGradedChartMorphism a q) :
    ∃ f : Away G x.val →+* Away J z.val,
      (∀ r, (f (sc G x.val r)).val =
        algebraMap D (Localization (Submonoid.powers z.val)) (a (algebraMap R A r))) ∧
      (∀ y : G d, f (actualPowerRatio x.property y) =
        actualPowerRatio z.property ⟨a y.val, a.map_mem y.property⟩) ∧
      inc z hd ≫ q = Spec.map (CommRingCat.ofHom f) ≫ inc x hd := by
  rcases z with ⟨z, hz'⟩
  change a x.val = z at hz
  subst z
  refine ⟨Away.map a x.val, ?_, ?_, hq.chart x.val x.property hd⟩
  · intro r
    let u := algebraMap R (G 0) r
    have hu : u.val ∈ G ((0 : ℕ) • d) := by rw [zero_smul]; exact u.property
    have he : sc G x.val r = Away.mk G x.property 0 u.val hu := by
      apply HomogeneousLocalization.val_injective
      change (fromZeroRingHom G _ u).val = _
      simp [fromZeroRingHom, Away.val_mk]
    rw [he, Away.map_mk]
    simp [Away.val_mk]
    rfl
  · intro y
    rw [actualPowerRatio, Away.map_mk]
    rfl

/-- Restricting the glued map along a graded test agrees with the
given graded arrow whenever their values on the component agree. -/
theorem actualPowerChartFormula_specialize (h : actualPowerChartFormula hd ρ s v p)
    (hc : ∀ x : Proj G, ∃ i, x ∈ Proj.basicOpen G (s i).val)
    (gen : ∀ i, actualPowerRatioGenerates (s i).property)
    {a : G →+*ᵍ J} {b : H →+*ᵍ J} {q : Proj J ⟶ Proj G} {r : Proj J ⟶ Proj H}
    (hq : ActualGradedChartMorphism a q) (hr : ActualGradedChartMorphism b r)
    (h₀ : ∀ x, b (algebraMap T B (ρ x)) = a (algebraMap R A x))
    (he : ∀ x, b (v x).val = a x.val) :
    r ≫ p = q := by
  let z (i : I) : J d := ⟨a (s i).val, a.map_mem (s i).property⟩
  have hcov (y : Proj J) : ∃ i, y ∈ Proj.basicOpen J (z i).val := by
    obtain ⟨i, hi⟩ := hc (q y)
    refine ⟨i, ?_⟩
    change y ∈ Proj.basicOpen J (a (s i).val)
    rw [← hq.opens _ (s i).property hd]
    exact hi
  apply byCharts hd z hcov
  intro i
  obtain ⟨f, hf, ef, hp⟩ := h i
  obtain ⟨g, hg, eg, hq'⟩ := fromGrading hd a (s i) (z i) rfl q hq
  obtain ⟨l, hl, el, hr'⟩ := fromGrading hd b (v (s i)) (z i) (he _) r hr
  have hfg : l.comp f = g := by
    apply gen i
    · apply RingHom.ext
      intro x
      apply HomogeneousLocalization.val_injective
      have hfx : f (sc G (s i).val x) = sc H (v (s i)).val (ρ x) :=
        DFunLike.congr_fun hf x
      change (l (f (sc G (s i).val x))).val = (g (sc G (s i).val x)).val
      rw [hfx, hl, hg, h₀]
    · intro x
      rw [RingHom.comp_apply, ef, el, eg]
      apply congrArg (actualPowerRatio (z i).property)
      exact Subtype.ext (he x)
  rw [← Category.assoc, hr', Category.assoc, hp, ← Spec.map_comp_assoc, hq', ← hfg]
  rfl

end WP.AlgebraicGeometry.MarkedCurves
