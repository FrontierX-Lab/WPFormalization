import Papers.WP.Proof.Geometry.Node.ProjectiveMarkedOpenBase

/-! Pairwise disjoint actual marked sections over D(T−1), using true opens
and the original affine chart injection. Their categorical intersections are empty. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Geometry.ProjectiveMarkedSmoothing
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ProjectiveSmoothingSections
open scoped Polynomial.Bivariate WP.Geometry.ProjectiveSmoothing WP.Geometry.ProjectiveZeroFiber
variable (K : Type*) [Field K]

private theorem disjoint_of_open {A B Z : Scheme} (f : A ⟶ Z) (g : B ⟶ Z)
    (U : Z.Opens) (hf : f ⁻¹ᵁ U = ⊤) (hg : g ⁻¹ᵁ U = ⊥) :
    Disjoint (Set.range f) (Set.range g) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨x, rfl⟩ ⟨y, hy⟩
  have hx : f x ∈ U := by change x ∈ f ⁻¹ᵁ U; rw [hf]; trivial
  have hn : ¬g y ∈ U := by change y ∉ g ⁻¹ᵁ U; rw [hg]; simp
  apply hn
  rw [hy]
  exact hx

private theorem disjoint_comp {A B S₁ S₂ S₃ : Scheme} (f : S₁ ⟶ S₃) (g : S₂ ⟶ S₃)
    (u : A ⟶ S₁) (v : B ⟶ S₂) (h : Disjoint (Set.range f) (Set.range g)) :
    Disjoint (Set.range (u ≫ f)) (Set.range (v ≫ g)) := by
  apply h.mono
  · rintro z ⟨x, rfl⟩; exact ⟨u x, rfl⟩
  · rintro z ⟨y, rfl⟩; exact ⟨v y, rfl⟩

theorem infinitySections_disjoint :
    Disjoint (Set.range (infinitySection K false)) (Set.range (infinitySection K true)) := by
  apply disjoint_of_open _ _ (ProjectiveSmoothing.standardChart K 0)
  · simpa [ProjectiveNodeComponents.activeIndex] using infinitySection_preimage_chart K false 0
  · simpa [ProjectiveNodeComponents.activeIndex] using infinitySection_preimage_chart K true 0

theorem infinity_moving_disjoint (b d : Bool) :
    Disjoint (Set.range (infinitySection K b)) (Set.range (movingSection K d)) := by
  apply Disjoint.symm
  apply disjoint_of_open _ _ (ProjectiveSmoothing.standardChart K 2)
  · have h := movingSection_preimage_chart K d 2
    change movingSection K d ⁻¹ᵁ _ = PrimeSpectrum.basicOpen (1 : Polynomial K) at h
    exact h.trans PrimeSpectrum.basicOpen_one
  · have hn : (2 : Fin 3) ≠ ProjectiveNodeComponents.activeIndex b := by cases b <;> decide
    exact (infinitySection_preimage_chart K b 2).trans (ite_eq_right hn)

theorem movingSections_on_open_disjoint :
    Disjoint (Set.range (baseEmbedding K ≫ movingSection K false))
      (Set.range (baseEmbedding K ≫ movingSection K true)) := by
  let f := Spec.map (CommRingCat.ofHom (movingPlaneMap K false).toRingHom)
  let g := Spec.map (CommRingCat.ofHom (movingPlaneMap K true).toRingHom)
  have hf : (baseEmbedding K ≫ f) ⁻¹ᵁ
      PrimeSpectrum.basicOpen (NodeAlgebra.innerX K - 1) = ⊤ := by
    erw [Scheme.Hom.comp_preimage]
    change baseEmbedding K ⁻¹ᵁ (Spec.map (CommRingCat.ofHom
      (movingPlaneMap K false).toRingHom) ⁻¹ᵁ _) = _
    rw [movingPlane_preimage_separator]
    exact (baseOpen K).ι_preimage_self
  have hg : (baseEmbedding K ≫ g) ⁻¹ᵁ
      PrimeSpectrum.basicOpen (NodeAlgebra.innerX K - 1) = ⊥ := by
    erw [Scheme.Hom.comp_preimage]
    change baseEmbedding K ⁻¹ᵁ (Spec.map (CommRingCat.ofHom
      (movingPlaneMap K true).toRingHom) ⁻¹ᵁ _) = _
    rw [movingPlane_preimage_separator]
    change baseEmbedding K ⁻¹ᵁ PrimeSpectrum.basicOpen (0 : Polynomial K) = ⊥
    erw [PrimeSpectrum.basicOpen_zero]
    rfl
  have hd := disjoint_of_open (baseEmbedding K ≫ f) (baseEmbedding K ≫ g) _ hf hg
  apply Set.disjoint_left.mpr
  rintro z ⟨x, rfl⟩ ⟨y, hy⟩
  have he : g (baseEmbedding K y) = f (baseEmbedding K x) := by
    apply (ProjectiveZeroFiber.familyZEmbedding K).isOpenEmbedding.injective
    exact hy
  exact (Set.disjoint_left.mp hd) ⟨x, rfl⟩ ⟨y, he⟩

theorem originalSections_on_open_pairwise_disjoint : Pairwise fun i j : Fin 4 =>
    Disjoint (Set.range (baseEmbedding K ≫ fourSections K i))
      (Set.range (baseEmbedding K ≫ fourSections K j)) := by
  have h01 := disjoint_comp _ _ (baseEmbedding K) (baseEmbedding K) (infinitySections_disjoint K)
  have h02 := disjoint_comp _ _ (baseEmbedding K) (baseEmbedding K) (infinity_moving_disjoint K false false)
  have h03 := disjoint_comp _ _ (baseEmbedding K) (baseEmbedding K) (infinity_moving_disjoint K false true)
  have h12 := disjoint_comp _ _ (baseEmbedding K) (baseEmbedding K) (infinity_moving_disjoint K true false)
  have h13 := disjoint_comp _ _ (baseEmbedding K) (baseEmbedding K) (infinity_moving_disjoint K true true)
  have h23 := movingSections_on_open_disjoint K
  intro i j hij
  fin_cases i
  · fin_cases j
    · exact (hij rfl).elim
    · exact h01
    · exact h02
    · exact h03
  · fin_cases j
    · exact h01.symm
    · exact (hij rfl).elim
    · exact h12
    · exact h13
  · fin_cases j
    · exact h02.symm
    · exact h12.symm
    · exact (hij rfl).elim
    · exact h23
  · fin_cases j
    · exact h03.symm
    · exact h13.symm
    · exact h23.symm
    · exact (hij rfl).elim

theorem marks_disjoint (i j : Fin 4) (hij : i ≠ j) :
    Disjoint (Set.range (mark K i)) (Set.range (mark K j)) := by
  have hd := originalSections_on_open_pairwise_disjoint K hij
  apply Set.disjoint_left.mpr
  rintro z ⟨x, rfl⟩ ⟨y, hy⟩
  have hi := congr($(mark_fst K i) x)
  have hj := congr($(mark_fst K j) y)
  apply (Set.disjoint_left.mp hd) (a := toTotal K (mark K i x))
  · exact ⟨x, hi.symm⟩
  · exact ⟨y, hj.symm.trans (congrArg (toTotal K) hy)⟩

theorem marks_pairwise_disjoint : Pairwise fun i j : Fin 4 =>
    Disjoint (Set.range (mark K i)) (Set.range (mark K j)) := marks_disjoint K

theorem marksIntersection_isEmpty (i j : Fin 4) (hij : i ≠ j) :
    IsEmpty ↑(pullback (C := Scheme) (mark K i) (mark K j)) :=
  Scheme.isEmpty_pullback _ _ (marks_disjoint K i j hij)

end WP.Geometry.ProjectiveMarkedSmoothing
