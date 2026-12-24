import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor

/-! Natural comparison of original Proj morphisms specified by graded affine charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory HomogeneousLocalization HomogeneousIdeal

namespace WP.AlgebraicGeometry.MarkedCurves

variable {A B C σ τ υ : Type} [CommRing A] [CommRing B] [CommRing C]
  [SetLike σ A] [SetLike τ B] [SetLike υ C]
  [AddSubgroupClass σ A] [AddSubgroupClass τ B] [AddSubgroupClass υ C]
  {G : ℕ → σ} {H : ℕ → τ} {J : ℕ → υ} [GradedRing G] [GradedRing H] [GradedRing J]

/-- The original map uses the indicated homogeneous localization on every positive chart. -/
def ActualProjChartReadout (f : G →+*ᵍ H) (a : Proj H ⟶ Proj G) : Prop :=
  ∀ {n : ℕ} {s : A} (hs : s ∈ G n) (hn : 0 < n),
    Proj.awayι H (f s) (f.map_mem hs) hn ≫ a =
      Spec.map (CommRingCat.ofHom (Away.map f s)) ≫ Proj.awayι G s hs hn

/-- The ordinary Proj map has its original affine chart readout. -/
theorem actualProjChartReadout_map (f : G →+*ᵍ H)
    (h : irrelevant H ≤ (irrelevant G).map f) :
    ActualProjChartReadout f (Proj.map f h) :=
  fun hs hn => Proj.awayι_comp_map f h hn _ hs

/-- Affine chart readouts compose by the original homogeneous localization arrows. -/
theorem ActualProjChartReadout.comp {f : G →+*ᵍ H} {g : H →+*ᵍ J}
    {a : Proj H ⟶ Proj G} {b : Proj J ⟶ Proj H}
    (ha : ActualProjChartReadout f a) (hb : ActualProjChartReadout g b) :
    ActualProjChartReadout (g.comp f) (b ≫ a) := by
  intro n s hs hn
  let i₀ := Proj.awayι G s hs hn
  let i₁ := Proj.awayι H (f s) (f.map_mem hs) hn
  let i₂ := Proj.awayι J (g (f s)) (g.map_mem (f.map_mem hs)) hn
  let u := Away.map f s
  let v := Away.map g (f s)
  let α := Spec.map (CommRingCat.ofHom u)
  let β := Spec.map (CommRingCat.ofHom v)
  have h₁ : i₁ ≫ a = α ≫ i₀ := ha (n := n) (s := s) hs hn
  have h₂ : i₂ ≫ b = β ≫ i₁ := hb (n := n) (s := f s) (f.map_mem hs) hn
  have hSpec : β ≫ α = Spec.map (CommRingCat.ofHom (v.comp u)) :=
    (Spec.map_comp (CommRingCat.ofHom u) (CommRingCat.ofHom v)).symm
  calc
    i₂ ≫ b ≫ a = β ≫ (i₁ ≫ a) := by rw [← Category.assoc, h₂, Category.assoc]
    _ = Spec.map (CommRingCat.ofHom (v.comp u)) ≫ i₀ := by
      rw [h₁, ← Category.assoc, hSpec]
    _ = Spec.map (CommRingCat.ofHom (Away.map (g.comp f) s)) ≫ i₀ :=
      congrArg (fun k : Away G s →+* Away J (g (f s)) => Spec.map (CommRingCat.ofHom k) ≫ i₀)
        (Away.map_comp f g s).symm

/-- A covered source determines the original morphism with the prescribed chart readout. -/
theorem ActualProjChartReadout.eq {f : G →+*ᵍ H} {a b : Proj H ⟶ Proj G}
    (ha : ActualProjChartReadout f a) (hb : ActualProjChartReadout f b)
    {ι : Type} (n : ι → ℕ) (s : ι → A) (hs : ∀ i, s i ∈ G (n i))
    (hn : ∀ i, 0 < n i) (hCover : ∀ x : Proj H, ∃ i, x ∈ Proj.basicOpen H (f (s i))) :
    a = b := by
  have hCov (x : Proj H) :
      ∃ i, x ∈ Set.range (Proj.awayι H (f (s i)) (f.map_mem (hs i)) (hn i)) := by
    obtain ⟨i, hi⟩ := hCover x
    refine ⟨i, ?_⟩
    change x ∈ (Proj.awayι H (f (s i)) (f.map_mem (hs i)) (hn i)).opensRange
    rwa [Proj.opensRange_awayι]
  let U : (Proj H).OpenCover := Scheme.Cover.mkOfCovers ι
    (fun i => Spec (CommRingCat.of (Away H (f (s i)))))
    (fun i => Proj.awayι H (f (s i)) (f.map_mem (hs i)) (hn i)) hCov (fun _ => inferInstance)
  apply U.hom_ext
  intro i
  exact (ha (hs i) (hn i)).trans (hb (hs i) (hn i)).symm

/-- A commuting graded square yields the same genuine projective morphism on both paths. -/
theorem actualProjChartReadout_equivariance {f : G →+*ᵍ H} (a : Proj H ⟶ Proj G)
    (ha : ActualProjChartReadout f a) (u : G →+*ᵍ G) (v : H →+*ᵍ H)
    (hu : irrelevant G ≤ (irrelevant G).map u)
    (hv : irrelevant H ≤ (irrelevant H).map v) (h : v.comp f = f.comp u)
    {ι : Type} (n : ι → ℕ) (s : ι → A) (hs : ∀ i, s i ∈ G (n i))
    (hn : ∀ i, 0 < n i) (hCover : ∀ x : Proj H, ∃ i, x ∈ Proj.basicOpen H (f (s i))) :
    Proj.map v hv ≫ a = a ≫ Proj.map u hu := by
  have hLeft : ActualProjChartReadout (v.comp f) (Proj.map v hv ≫ a) :=
    ActualProjChartReadout.comp ha (actualProjChartReadout_map v hv)
  have hRight : ActualProjChartReadout (f.comp u) (a ≫ Proj.map u hu) :=
    ActualProjChartReadout.comp (actualProjChartReadout_map u hu) ha
  have hRight' : ActualProjChartReadout (v.comp f) (a ≫ Proj.map u hu) := h.symm ▸ hRight
  apply ActualProjChartReadout.eq hLeft hRight' n s hs hn
  intro x
  obtain ⟨i, hi⟩ := hCover (Proj.map v hv x)
  refine ⟨i, ?_⟩
  change x ∈ Proj.basicOpen H (v (f (s i)))
  rw [← Proj.map_preimage_basicOpen v hv]
  exact hi

end WP.AlgebraicGeometry.MarkedCurves
