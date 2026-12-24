import Papers.WP.Proof.AlgebraicGeometry.ActualProjFiniteCutMoving
import Papers.WP.Proof.AlgebraicGeometry.ActualProjHomogeneousCutSupport
import Papers.WP.Proof.AlgebraicGeometry.ActualProjNonemptyHomogeneousCut
import Papers.WP.Proof.AlgebraicGeometry.ActualProjSurjectiveRange
import Papers.WP.Proof.AlgebraicGeometry.ActualProjZeroDimensionalCutFinite

/-! A prescribed-degree moving cut as an actual finite projective quotient. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory TopologicalSpace Topology

namespace WP.AlgebraicGeometry

universe u

/-- The graded quotient by the chosen equations has exactly their common zero set. -/
theorem actualProj_range_homogeneousCut
    {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] (L : List A) (h : ∀ s ∈ L, ∃ d : ℕ, s ∈ 𝒜 d) :
    Set.range (actualProjMapOfSurjective
      (actualHomogeneousQuotientMk 𝒜 (actualHomogeneousCutIdeal 𝒜 L h))
      Ideal.Quotient.mk_surjective) = {x : Proj 𝒜 | ∀ s ∈ L, x ∉ Proj.basicOpen 𝒜 s} := by
  let I := actualHomogeneousCutIdeal 𝒜 L h
  let q := actualHomogeneousQuotientMk 𝒜 I
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  have hKer : RingHom.ker q = I.toIdeal := Ideal.mk_ker
  ext x
  change x ∈ Set.range (actualProjMapOfSurjective q hq) ↔ ∀ s ∈ L, x ∉ Proj.basicOpen 𝒜 s
  rw [actualProjMapOfSurjective_mem_range_iff q hq, hKer]
  exact actualProj_contains_homogeneousCutIdeal_iff 𝒜 L h x

/-- If a section degree is basepoint-free, a list of that degree cuts out a
finite scheme over the original field and misses the given smaller closed set. -/
theorem exists_actualProj_finite_moving_quotient
    {K A : Type u} [Field K] [Infinite K] [CommRing A] [Algebra K A]
    (𝒜 : ℕ → Submodule K A) [GradedRing 𝒜] [NoetherianSpace (Proj 𝒜)]
    (p : Proj 𝒜 ⟶ Spec (CommRingCat.of K)) [IsProper p] {d n : ℕ}
    (hBasepointFree : ∀ x : Proj 𝒜, ∃ f : 𝒜 d, x ∈ Proj.basicOpen 𝒜 (f : A))
    {T : Set (Proj 𝒜)} (hT : IsClosed T)
    (hDim : topologicalKrullDim (Proj 𝒜) ≤ n) (hBad : topologicalKrullDim T < n) :
    ∃ L : List A, L.length = n ∧ ∃ h : ∀ s ∈ L, s ∈ 𝒜 d,
      let I := actualHomogeneousCutIdeal 𝒜 L (fun s hs => ⟨d, h s hs⟩)
      let i := actualProjMapOfSurjective (actualHomogeneousQuotientMk 𝒜 I)
        Ideal.Quotient.mk_surjective
      IsFinite (i ≫ p) ∧ Disjoint (Set.range i) T := by
  obtain ⟨L, hLength, hHom, hZero, hAvoid⟩ :=
    exists_actualProj_moving_cut_support_prescribedDegree 𝒜 hBasepointFree hT hDim hBad
  refine ⟨L, hLength, hHom, ?_⟩
  let h : ∀ s ∈ L, ∃ e : ℕ, s ∈ 𝒜 e := fun s hs => ⟨d, hHom s hs⟩
  let I := actualHomogeneousCutIdeal 𝒜 L h
  let q := actualHomogeneousQuotientMk 𝒜 I
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  let i := actualProjMapOfSurjective q hq
  let S := {x : Proj 𝒜 | ∀ s ∈ L, x ∉ Proj.basicOpen 𝒜 s}
  have hRange : Set.range i = S := actualProj_range_homogeneousCut 𝒜 L h
  have hClosed : IsClosedImmersion i := actualProjMapOfSurjective_isClosedImmersion q hq
  let intoSupport (x : Proj (actualHomogeneousQuotientGrade 𝒜 I)) : S :=
    ⟨i x, hRange ▸ Set.mem_range_self x⟩
  have hInto : IsInducing intoSupport :=
    (IsInducing.subtypeVal.of_comp_iff (f := intoSupport)).mp hClosed.isClosedEmbedding.isInducing
  have hCutDim : topologicalKrullDim (Proj (actualHomogeneousQuotientGrade 𝒜 I)) ≤ 0 :=
    hInto.topologicalKrullDim_le.trans hZero
  change IsFinite (i ≫ p) ∧ Disjoint (Set.range i) T
  rw [hRange]
  exact ⟨actualProjHomogeneousQuotient_finite_of_dim_le_zero 𝒜 I p hCutDim, hAvoid⟩

/-- At the full dimension of the original projective scheme the finite moving
cut is nonempty. The source retains its quotient scheme structure. -/
theorem exists_actualProj_nonempty_finite_moving_quotient
    {K A : Type u} [Field K] [Infinite K] [CommRing A] [Algebra K A] [IsNoetherianRing A]
    (𝒜 : ℕ → Submodule K A) [GradedRing 𝒜] [IsDomain (𝒜 0)] [NoetherianSpace (Proj 𝒜)]
    (p : Proj 𝒜 ⟶ Spec (CommRingCat.of K)) [IsProper p] {d n : ℕ} (hd : 0 < d)
    (hUnit : ∀ x ∈ 𝒜 0, x ≠ (0 : A) → IsUnit x)
    (hBasepointFree : ∀ x : Proj 𝒜, ∃ f : 𝒜 d, x ∈ Proj.basicOpen 𝒜 (f : A))
    {T : Set (Proj 𝒜)} (hT : IsClosed T)
    (hDim : topologicalKrullDim (Proj 𝒜) = n) (hBad : topologicalKrullDim T < n) :
    ∃ L : List A, L.length = n ∧ ∃ h : ∀ s ∈ L, s ∈ 𝒜 d,
      let I := actualHomogeneousCutIdeal 𝒜 L (fun s hs => ⟨d, h s hs⟩)
      let i := actualProjMapOfSurjective (actualHomogeneousQuotientMk 𝒜 I)
        Ideal.Quotient.mk_surjective
      IsFinite (i ≫ p) ∧ Disjoint (Set.range i) T ∧
        Nonempty (Proj (actualHomogeneousQuotientGrade 𝒜 I)) := by
  obtain ⟨L, hLength, hHom, hFinite, hAvoid⟩ :=
    exists_actualProj_finite_moving_quotient 𝒜 p hBasepointFree hT hDim.le hBad
  refine ⟨L, hLength, hHom, hFinite, hAvoid, ?_⟩
  have hLengthDim : L.length ≤ topologicalKrullDim (Proj 𝒜) := by
    rw [hLength, hDim]
  obtain ⟨x, hx⟩ := exists_actualProj_point_on_homogeneous_cut 𝒜 hUnit L
    (fun s hs => ⟨d, hd, hHom s hs⟩) hLengthDim
  have hxRange := (Set.ext_iff.mp (actualProj_range_homogeneousCut 𝒜 L
    (fun s hs => ⟨d, hHom s hs⟩)) x).mpr hx
  obtain ⟨y, _⟩ := hxRange
  exact ⟨y⟩

end WP.AlgebraicGeometry
