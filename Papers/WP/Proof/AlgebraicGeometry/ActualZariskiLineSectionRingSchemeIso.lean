import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionRingGrading

/-! Pullback of the actual power coefficients along an isomorphism of
total schemes gives an isomorphism of the actual graded section rings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace WP.AlgebraicGeometry

variable {X Y : Scheme.{0}} {ι : Type} (O : ι → X.Opens)
  (u : ∀ i j, Γ(X, O i ⊓ O j)) (f : Y ⟶ X) [IsIso f]

private abbrev pullbackOpen (i : ι) := f ⁻¹ᵁ O i
private abbrev pullbackTransition := actualZariskiGluedLine_restrictTransition O u f
private abbrev Grade (d : ℕ) := actualZariskiLinePowerSections O u d
private abbrev ChangedGrade (d : ℕ) :=
  actualZariskiLinePowerSections (pullbackOpen O f) (pullbackTransition O u f) d

private abbrev window (i : ι) := (⊤ : X.Opens) ⊓ O i
private abbrev overlap (i j : ι) := (⊤ : X.Opens) ⊓ (O i ⊓ O j)
private abbrev ringRes {Z : Scheme.{0}} {U V : Z.Opens} (h : V ≤ U) :=
  (Z.presheaf.map (homOfLE h).op).hom

private def appRingEquiv (W : X.Opens) : Γ(X, W) ≃+* Γ(Y, f ⁻¹ᵁ W) := by
  letI := f.isIso_app W (by rw [Scheme.Hom.opensRange_of_isIso]; exact le_top)
  exact (asIso (f.app W)).commRingCatIsoToRingEquiv

omit [IsIso f] in
private theorem appRingEquiv_natural {U V : X.Opens} (h : V ≤ U) (a : Γ(X, U)) :
    f.app V (ringRes h a) = ringRes (f.preimage_mono h) (f.app U a) :=
  ConcreteCategory.congr_hom (f.naturality (homOfLE h).op) a

set_option maxHeartbeats 500000 in
-- Solve exactly the literal coefficient equations via the ring isomorphisms on all opens.
/-- For an actual isomorphism of total schemes, pulling back every
homogeneous power sends the actual coefficients bijectively. -/
def actualZariskiLinePowerSections_pullbackIso (d : ℕ) : Grade O u d ≃+ ChangedGrade O u f d := by
  refine AddEquiv.ofBijective (actualZariskiLinePowerSections_pullback O u f d) ⟨?_, ?_⟩
  · intro a b h
    apply Subtype.ext
    funext i
    apply (appRingEquiv f (window O i)).injective
    exact congrArg (fun x : ChangedGrade O u f d => x.val i) h
  · intro a
    let b (i : ι) := (appRingEquiv f (window O i)).symm (a.val i)
    have hb (i : ι) : f.app (window O i) (b i) = a.val i :=
      (appRingEquiv f (window O i)).apply_symm_apply (a.val i)
    let t : Grade O u d := ⟨b, by
      intro i j
      let W := overlap O i j
      let hi : W ≤ window O i := inf_le_inf_left _ inf_le_left
      let hj : W ≤ window O j := inf_le_inf_left _ inf_le_right
      let h : W ≤ O i ⊓ O j := inf_le_right
      change ringRes hi (b i) = ringRes h (u i j ^ d) * ringRes hj (b j)
      apply (appRingEquiv f W).injective
      change f.app W (ringRes hi (b i)) =
        f.app W (ringRes h (u i j ^ d) * ringRes hj (b j))
      rw [map_mul, appRingEquiv_natural f hi, appRingEquiv_natural f hj,
        appRingEquiv_natural f h, hb, hb, map_pow]
      exact a.property i j⟩
    refine ⟨t, Subtype.ext (funext fun i => ?_)⟩
    exact hb i

/-- An isomorphism of original total schemes induces the actual
coefficientwise isomorphism of the graded section rings. -/
def actualZariskiLineSectionRing_pullbackIso :
    actualZariskiLineSectionRing O u ≃+*
      actualZariskiLineSectionRing (pullbackOpen O f) (pullbackTransition O u f) := by
  let e := DirectSum.congrAddEquiv (actualZariskiLinePowerSections_pullbackIso O u f)
  refine RingEquiv.ofBijective (actualZariskiLineSectionRing_pullback O u f) ?_
  have h : (actualZariskiLineSectionRing_pullback O u f).toAddMonoidHom = e.toAddMonoidHom := by
    apply DirectSum.addHom_ext (β := Grade O u)
    intro d a
    change actualZariskiLineSectionRing_pullback O u f (DirectSum.of (Grade O u) d a) =
      e (DirectSum.of (Grade O u) d a)
    rw [actualZariskiLineSectionRing_pullback_of]
    change DirectSum.of (ChangedGrade O u f) d (actualZariskiLinePowerSections_pullback O u f d a) =
      (DirectSum.congrAddEquiv (actualZariskiLinePowerSections_pullbackIso O u f)).toAddMonoidHom
        (DirectSum.of (Grade O u) d a)
    rw [DirectSum.coe_congrAddEquiv, DirectSum.map_of]
    rfl
  change Function.Bijective (actualZariskiLineSectionRing_pullback O u f).toAddMonoidHom
  rw [h]
  exact e.bijective

/-- Pullback under an actual scheme isomorphism preserves each degree
of the literal section ring and detects membership in that degree. -/
theorem actualZariskiLineSectionRing_pullbackIso_mem_grade (d : ℕ)
    (a : actualZariskiLineSectionRing O u) :
    actualZariskiLineSectionRing_pullbackIso O u f a ∈
        actualZariskiLineSectionRing_grade (pullbackOpen O f) (pullbackTransition O u f) d ↔
      a ∈ actualZariskiLineSectionRing_grade O u d := by
  let e := actualZariskiLineSectionRing_pullbackIso O u f
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨a₀, ha₀⟩ := (actualZariskiLinePowerSections_pullbackIso O u f d).surjective b
    have h₀ : actualZariskiLinePowerSections_pullback O u f d a₀ = b := ha₀
    refine ⟨a₀, e.injective ?_⟩
    change actualZariskiLineSectionRing_pullback O u f (DirectSum.of (Grade O u) d a₀) = e a
    rw [actualZariskiLineSectionRing_pullback_of, h₀]
    exact hb
  · rintro ⟨x, rfl⟩
    exact ⟨actualZariskiLinePowerSections_pullback O u f d x,
      (actualZariskiLineSectionRing_pullback_of O u f d x).symm⟩

/-- The total-scheme isomorphism acts on the original degree-zero
sections by the genuine structural pullback on that scheme. -/
theorem actualZariskiLineSectionRing_pullbackIso_structureMap (a : Γ(X, ⊤)) :
    actualZariskiLineSectionRing_pullbackIso O u f
        (actualZariskiLineSectionRing_structureMap O u a) =
      actualZariskiLineSectionRing_structureMap (pullbackOpen O f) (pullbackTransition O u f)
        (f.appTop a) :=
  DFunLike.congr_fun (actualZariskiLineSectionRing_pullback_structureMap O u f) a

section Composition

variable {Z : Scheme.{0}} (g : Z ⟶ Y)

omit [IsIso f] in
/-- On the literal section-ring coefficients, following two genuine
scheme morphisms equals applying their composite. -/
theorem actualZariskiLineSectionRing_pullback_comp :
    (actualZariskiLineSectionRing_pullback (pullbackOpen O f) (pullbackTransition O u f) g).comp
        (actualZariskiLineSectionRing_pullback O u f) =
      actualZariskiLineSectionRing_pullback O u (g ≫ f) := by
  apply DirectSum.ringHom_ext
  intro n a
  change actualZariskiLineSectionRing_pullback (pullbackOpen O f) (pullbackTransition O u f) g
      (actualZariskiLineSectionRing_pullback O u f (DirectSum.of (Grade O u) n a)) =
    actualZariskiLineSectionRing_pullback O u (g ≫ f) (DirectSum.of (Grade O u) n a)
  rw [actualZariskiLineSectionRing_pullback_of, actualZariskiLineSectionRing_pullback_of,
    actualZariskiLineSectionRing_pullback_of]
  apply congrArg (DirectSum.of _ n)
  apply Subtype.ext
  funext i
  rfl

end Composition

end WP.AlgebraicGeometry
