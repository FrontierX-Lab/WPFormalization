import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor

/-! A chart formula for graded maps inducing a morphism on Proj.
This formulation also applies when only the pulled basic opens
are known to cover, as happens for a nonflat change of ground. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory HomogeneousLocalization HomogeneousIdeal

namespace WP.AlgebraicGeometry.MarkedCurves

variable {A B C σ τ υ : Type}
    [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] {G : ℕ → σ} [GradedRing G]
    [CommRing B] [SetLike τ B] [AddSubgroupClass τ B] {H : ℕ → τ} [GradedRing H]
    [CommRing C] [SetLike υ C] [AddSubgroupClass υ C] {J : ℕ → υ} [GradedRing J]

/-- The morphism has the prescribed inverse images of basic opens and
the prescribed map on each degree-zero localization. -/
structure ActualGradedChartMorphism (f : G →+*ᵍ H) (p : Proj H ⟶ Proj G) : Prop where
  opens : ∀ {d : ℕ} (s : A), s ∈ G d → 0 < d →
    p ⁻¹ᵁ Proj.basicOpen G s = Proj.basicOpen H (f s)
  chart : ∀ {d : ℕ} (s : A) (hs : s ∈ G d) (hd : 0 < d),
    Proj.awayι H (f s) (f.map_mem hs) hd ≫ p =
      Spec.map (CommRingCat.ofHom (Away.map f s)) ≫ Proj.awayι G s hs hd

/-- The usual graded Proj morphism satisfies the local criterion. -/
theorem actualGradedChartMorphism_map (f : G →+*ᵍ H)
    (hf : irrelevant H ≤ (irrelevant G).map f) :
    ActualGradedChartMorphism f (Proj.map f hf) where
  opens s _ _ := Proj.map_preimage_basicOpen f hf s
  chart s hs hd := Proj.awayι_comp_map f hf hd s hs

/-- Compatible maps can be composed chart by chart, without constructing
an additional map from the irrelevant ideal of the composite. -/
theorem ActualGradedChartMorphism.comp {f : G →+*ᵍ H} {g : H →+*ᵍ J}
    {p : Proj H ⟶ Proj G} {q : Proj J ⟶ Proj H}
    (hp : ActualGradedChartMorphism f p) (hq : ActualGradedChartMorphism g q) :
    ActualGradedChartMorphism (g.comp f) (q ≫ p) where
  opens s hs hd := by
    change q ⁻¹ᵁ (p ⁻¹ᵁ Proj.basicOpen G s) = Proj.basicOpen J (g (f s))
    rw [hp.opens s hs hd, hq.opens (f s) (f.map_mem hs) hd]
  chart s hs hd := by
    change Proj.awayι J (g (f s)) (g.map_mem (f.map_mem hs)) hd ≫ q ≫ p = _
    rw [← Category.assoc, hq.chart (f s) (f.map_mem hs) hd, Category.assoc, hp.chart s hs hd,
      ← Spec.map_comp_assoc, Away.map_comp]
    rfl

end WP.AlgebraicGeometry.MarkedCurves
