import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalSimplePoleMarkFibre
import Papers.WP.Proof.AlgebraicGeometry.ActualIntegralCurveProperMap
import Papers.WP.Proof.AlgebraicGeometry.ActualGenusZeroCurveFromCartierPoint

/-! The simple pole has scheme-theoretic degree one on every proper integral
curve through the mark whose marking square is Cartesian. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.RelativeP1 WP.Geometry.GroundSections
open scoped WP.Geometry.RelativeP1

namespace WP.AlgebraicGeometry.MarkedCurves.ActualMarkSimplePole

variable {K : Type} [Field K] {S X Z : Scheme.{0}}

private abbrev k := Spec (CommRingCat.of K)
private abbrev zero := Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : K)))

/-- The point at infinity for the chart carrying the regular coordinate of the pole. -/
def polePoint (K : Type) [Field K] : Spec (CommRingCat.of K) ⟶ projectiveLine K :=
  zero (K := K) ≫ linePolynomialChart K false

set_option maxHeartbeats 2200000 in
-- The preimage of the point is contained in the inverse chart even scheme-theoretically.
private theorem projective_fibre (E : Z ⟶ projectiveLine K) (j : k (K := K) ⟶ Z)
    (A : Z.Opens) (a : A.toScheme ⟶ Spec (CommRingCat.of (Polynomial K)))
    (ha : A.ι ≫ E = a ≫ linePolynomialChart K false)
    (hj : ∀ z, E z ∉ (linePolynomialChart K true).opensRange ↔ z ∈ Set.range j)
    (j' : k (K := K) ⟶ A.toScheme) (hj' : j' ≫ A.ι = j)
    (H : IsPullback j' (𝟙 _) a (zero (K := K))) :
    IsPullback j (𝟙 _) E (polePoint K) := by
  let p := polePoint K
  have hp : j ≫ E = (𝟙 _) ≫ p := by
    rw [← hj', Category.assoc, ha, ← Category.assoc, H.w, Category.assoc]
    rfl
  let P := pullback E p
  let u : P ⟶ Z := pullback.fst E p
  let w : P ⟶ k (K := K) := pullback.snd E p
  have hA : Set.range u ⊆ Set.range A.ι := by
    rintro _ ⟨z,rfl⟩
    have h : E (u z) = E (j (w z)) := by
      change (u ≫ E) z = (j ≫ E) (w z)
      rw [hp, Category.id_comp, pullback.condition]
      rfl
    have hz : u z ∈ Set.range j := (hj _).mp (h.symm ▸ (hj _).mpr (Set.mem_range_self _))
    obtain ⟨b,hb⟩ := hz
    exact ⟨j' b, (congrArg (fun f : k (K := K) ⟶ Z => f b) hj').trans hb⟩
  let v := IsOpenImmersion.lift A.ι u hA
  have hv : v ≫ A.ι = u := IsOpenImmersion.lift_fac _ _ _
  have hv' : v ≫ a = w ≫ zero (K := K) := by
    apply (cancel_mono (linePolynomialChart K false)).mp
    rw [Category.assoc, ← ha, ← Category.assoc, hv, Category.assoc]
    exact pullback.condition
  let l := pullback.lift j (𝟙 _) hp
  have hwj : w ≫ j = u := by
    have h := H.lift_snd v w hv'
    change H.lift v w hv' ≫ (𝟙 _) = w at h
    rw [Category.comp_id] at h
    rw [← hj', ← Category.assoc, ← h, H.lift_fst, hv]
  let e : k (K := K) ≅ P := {
    hom := l
    inv := w
    hom_inv_id := pullback.lift_snd _ _ _
    inv_hom_id := by
      apply pullback.hom_ext
      · change (w ≫ l) ≫ u = (𝟙 _) ≫ u
        rw [Category.assoc, pullback.lift_fst, hwj, Category.id_comp]
      · simp [l,w] }
  exact IsPullback.of_iso_pullback ⟨hp⟩ e (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

variable {σ : S ⟶ X} [IsClosedImmersion σ] {W : X.Opens} (s : ActualMarkSimplePole σ W)
    (i : Z ⟶ X) (q : Z ⟶ k (K := K)) (j : k (K := K) ⟶ Z) {b : k (K := K) ⟶ S}

set_option maxHeartbeats 2400000 in
-- Both chart identities and the pullback comparison retain the scheme structure at the mark.
/-- The projective coordinate has precisely the original marked point as its
scheme-theoretic pole fibre and agrees with the original function away from it. -/
theorem exists_projectiveMap_mark (hi : i ⁻¹ᵁ W = ⊤) (H : IsPullback j b i σ)
    (hj : j ≫ q = 𝟙 _) (hu : IsAffineOpen (i ⁻¹ᵁ s.U.val)) :
    let V := i ⁻¹ᵁ (W ⊓ actualSectionComplement σ)
    let f := i.app (W ⊓ actualSectionComplement σ) s.f
    ∃ E : Z ⟶ projectiveLine K, E ≫ lineStructureMorphism K = q ∧
      IsPullback j (𝟙 _) E (polePoint K) ∧
      (∀ z, E z ∉ (linePolynomialChart K true).opensRange ↔ z ∈ Set.range j) ∧
      V.ι ≫ E = sectionMorphism (V.ι ≫ q) (V.topIso.inv f) ≫ linePolynomialChart K true := by
  let U := i ⁻¹ᵁ s.U.val
  let V := i ⁻¹ᵁ (W ⊓ actualSectionComplement σ)
  let t := i.app s.U.val s.t
  let a := i.app s.U.val s.a
  let A := Z.basicOpen (1 + t * a)
  let : IsClosedImmersion j := isClosedImmersion_of_comp_eq_id q j hj
  obtain ⟨E,w,hE,hV,hc,hf,hg⟩ := s.exists_projectiveMap i q hi
  have hR : Set.range j = i ⁻¹' Set.range σ := by
    have h := congrArg (fun f : k (K := K) ⟶ Z => Set.range f) H.isoPullback_hom_fst
    rw [← h]
    change Set.range (pullback.fst i σ ∘ H.isoPullback.hom) = _
    rw [Set.range_comp, Set.range_eq_univ.mpr H.isoPullback.hom.surjective,
      Set.image_univ, Scheme.Pullback.range_fst]
  have hR' (z : Z) : z ∉ V ↔ z ∈ Set.range j := by
    rw [hR]
    have hz : i z ∈ W := show z ∈ i ⁻¹ᵁ W from hi.symm ▸ Opens.mem_top z
    change ¬(i z ∈ W ∧ i z ∉ Set.range σ) ↔ i z ∈ Set.range σ
    simp only [hz, true_and, not_not]
  have hp (z : Z) : E z ∉ (linePolynomialChart K true).opensRange ↔ z ∈ Set.range j := by
    change z ∉ E ⁻¹ᵁ (linePolynomialChart K true).opensRange ↔ _
    rw [hV]
    exact hR' z
  have hA : Set.range j ⊆ Set.range A.ι := by
    rw [A.range_ι]
    intro z hz
    have h : z ∈ A ⊔ V := hc.symm ▸ Opens.mem_top z
    exact h.resolve_right ((hR' z).mpr hz)
  have hAU : A ≤ U := Z.basicOpen_le _
  have hU : Set.range j ⊆ Set.range U.ι := by
    rw [U.range_ι]
    rw [A.range_ι] at hA
    exact hA.trans hAU
  let j₀ := IsOpenImmersion.lift U.ι j hU
  let j₁ := IsOpenImmersion.lift A.ι j hA
  have h₀ : j₀ ≫ U.ι = j := IsOpenImmersion.lift_fac _ _ _
  have h₁ : j₁ ≫ A.ι = j := IsOpenImmersion.lift_fac _ _ _
  have hK : RingHom.ker (U.topIso.inv ≫ j₀.appTop).hom = Ideal.span {t} := by
    rw [← actualRationalPoint_kernelOnAffineOpen hu j₀ j h₀]
    exact s.pulledBackGenerator H hu
  have hAff : IsAffineOpen A := hu.basicOpen _
  let : IsAffine A.toScheme := hAff
  let g := actualPoleRestrict hAU t * (w : Γ(Z,A))
  have hG : j₁ ≫ A.ι ≫ q = 𝟙 _ := by rw [← Category.assoc, h₁, hj]
  have hL := actualAffineSectionMorphism_zero_isPullback (A.ι ≫ q) j₁ hG (A.topIso.inv g)
    (actualRationalPoint_kernelOnSmallerAffineOpen hu hAff hAU j₀ j₁ j h₀ h₁ t hK g w rfl)
  exact ⟨E,hE,projective_fibre E j A _ hg hp j₁ h₁ hL,hp,hf⟩

set_option maxHeartbeats 2000000 in
-- A single reduced pole fibre forces degree one on the original integral curve.
/-- Every proper integral test curve of dimension one carrying this Cartesian
point is identified with the projective line by the actual pole coordinate. -/
theorem exists_projectiveIso [IsIntegral Z] [IsProper q]
    (hDim : topologicalKrullDim Z = 1)
    (hi : i ⁻¹ᵁ W = ⊤) (H : IsPullback j b i σ)
    (hj : j ≫ q = 𝟙 _) (hu : IsAffineOpen (i ⁻¹ᵁ s.U.val)) :
    let V := i ⁻¹ᵁ (W ⊓ actualSectionComplement σ)
    let f := i.app (W ⊓ actualSectionComplement σ) s.f
    ∃ e : Z ≅ projectiveLine K, e.hom ≫ lineStructureMorphism K = q ∧
      IsPullback j (𝟙 _) e.hom (polePoint K) ∧
      (∀ z, e.hom z ∉ (linePolynomialChart K true).opensRange ↔ z ∈ Set.range j) ∧
      V.ι ≫ e.hom = sectionMorphism (V.ι ≫ q) (V.topIso.inv f) ≫ linePolynomialChart K true := by
  obtain ⟨E,hE,hP,hR,hf⟩ := s.exists_projectiveMap_mark i q j hi H hj hu
  let z := IsLocalRing.closedPoint K
  obtain ⟨x,hx⟩ : ∃ x : Z, x ≠ j z := by
    by_contra! h
    let : Subsingleton ↥Z := ⟨fun y v => (h y).trans (h v).symm⟩
    have h₀ := topologicalKrullDim_zero_of_discreteTopology ↥Z
    rw [hDim] at h₀
    norm_num at h₀
  have hDistinct : E x ≠ E (j z) := by
    intro he
    have h : E x ∉ (linePolynomialChart K true).opensRange := by
      rw [he]
      exact (hR _).mpr (Set.mem_range_self _)
    obtain ⟨v,hv⟩ := (hR x).mp h
    exact hx (hv.symm.trans (congrArg j (Subsingleton.elim _ _)))
  let : IsProper (lineStructureMorphism K) :=
    WP.Geometry.ProjectiveLineRigidity.lineStructure_proper K
  let : IsProper (E ≫ lineStructureMorphism K) := hE.symm ▸ ‹IsProper q›
  let : IsProper E := IsProper.of_comp E (lineStructureMorphism K)
  let : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian q
  let : CompactSpace ↥Z := QuasiCompact.compactSpace_of_compactSpace q
  let : IsNoetherian Z := ⟨⟩
  let : IsIso (hP.isoPullback.hom ≫ pullback.snd E (polePoint K)) := by
    rw [hP.isoPullback_hom_snd]
    infer_instance
  let : IsIso (pullback.snd E (polePoint K)) := IsIso.of_isIso_comp_left hP.isoPullback.hom _
  let : IsIso E := actualIntegralCurve_toProjectiveLine_isIso_of_fibre K K E hDim.le
    hDistinct (polePoint K)
  exact ⟨asIso E,hE,hP,hR,hf⟩

end WP.AlgebraicGeometry.MarkedCurves.ActualMarkSimplePole
