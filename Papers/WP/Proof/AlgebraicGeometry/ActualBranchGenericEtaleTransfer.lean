import Papers.WP.Proof.AlgebraicGeometry.ActualBranchGenericOpenLift

/-! Pull the original étale cover to a generic test chart missing the labelled sections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


open scoped TensorProduct nonZeroDivisors
open IsLocalRing StableBranchCover WP.Geometry.NonzeroProjectiveLine
open WP.Geometry.ProjectiveNodeComponents

theorem pull_etale {X Y T N S Z : Scheme.{0}} {i : X ⟶ N} {f : X ⟶ Y}
    {j : N ⟶ T} {u : Y ⟶ T} {a : Z ⟶ N} {q : Z ⟶ S}
    (h : IsPullback i f j u) [Etale f] (t : S ⟶ Y)
    (h' : IsPullback a q j (t ≫ u)) : Etale q := by
  let w := h.lift a (q ≫ t) (h'.w.trans (Category.assoc _ _ _).symm)
  have he : IsPullback w q f t := by
    refine IsPullback.of_right ?_ (h.lift_snd _ _ _) h
    rw [show w ≫ i = a from h.lift_fst _ _ _]
    exact h'
  exact MorphismProperty.of_isPullback he inferInstance

variable {R K : Type} [CommRing R] [Field K] [Algebra R K]
    {X N T : Scheme.{0}} {p : T ⟶ Spec (CommRingCat.of R)}
    {i : X ⟶ N} {j : N ⟶ T}
    {q : X ⟶ Spec (CommRingCat.of K)} {f : X ⟶ projectiveLine K}
    {u : projectiveLine K ⟶ T}

local notation "η" => Spec.algebraMap R K
local notation "π" => lineStructureMorphism K

theorem generic_etale_transfer (J : Boundary K)
    (hY : IsPullback u (π) p (η)) (hX : IsPullback i q (j ≫ p) (η))
    (he : i ≫ j = f ≫ u) (hf : f ≫ π = q) (het : Etale (f ∣_ J.complement))
    (b : Fin J.size → (Spec (CommRingCat.of R) ⟶ T))
    (hb : ∀ l, J.marks l ≫ u = η ≫ b l)
    {M C : Scheme.{0}} {a : C ⟶ N} {r : C ⟶ M} {v : M ⟶ T}
    (H : IsPullback a r j v) (s : M ⟶ Spec (CommRingCat.of K)) (hs : v ≫ p = s ≫ η)
    (hc : ∀ l, Disjoint (Set.range v) (Set.range (b l))) : Etale r := by
  have h : IsPullback i f j u := by
    refine IsPullback.of_bot ?_ he hY
    rwa [hf]
  let t := hY.lift v s hs
  have ht : t ≫ u = v := hY.lift_fst _ _ _
  have hr : Set.range t ⊆ Set.range J.complement.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    by_contra h'
    have hz : t z ∈ (J.complement : Set _)ᶜ := h'
    rw [J.support] at hz
    obtain ⟨l, hl⟩ := hz
    change J.marks l (closedPoint K) = t z at hl
    apply Set.disjoint_left.mp (hc l) (Set.mem_range_self z)
    refine ⟨η (closedPoint K), ?_⟩
    rw [← Scheme.Hom.comp_apply, ← hb, Scheme.Hom.comp_apply, hl,
      ← Scheme.Hom.comp_apply, ht]
  let w := IsOpenImmersion.lift J.complement.ι t hr
  have hw : w ≫ J.complement.ι = t := IsOpenImmersion.lift_fac _ _ _
  apply pull_etale ((isPullback_morphismRestrict f J.complement).flip.paste_horiz h) w
  rwa [← Category.assoc, hw, ht]

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
