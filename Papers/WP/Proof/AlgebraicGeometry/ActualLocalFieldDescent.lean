import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedFibreAlgebraicFieldChange
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalFieldPullback
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import Mathlib.AlgebraicGeometry.Morphisms.Integral
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent

/-! Smooth and nodal charts on the original ground field and its actual field pullback. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MorphismProperty TopologicalSpace

namespace WP.Geometry.Prestable

variable {K L : Type} [Field K] [Field L] (f : K →+* L)
variable {X Y : Scheme.{0}}
variable {p : Y ⟶ Spec (CommRingCat.of L)} {q : X ⟶ Spec (CommRingCat.of K)} {g : Y ⟶ X}

local notation "b" => Spec.map (CommRingCat.ofHom f)

private theorem fieldSpec_surjective : Surjective b :=
  ⟨fun x => ⟨IsLocalRing.closedPoint L, Subsingleton.elim _ x⟩⟩

/-- Smoothness descends along the actual base change of an arbitrary field map. -/
theorem smooth_of_actual_fieldPullback (H : IsPullback g p q b) (hs : Smooth p) : Smooth q := by
  let Q : MorphismProperty Scheme.{0} := @Surjective ⊓ @Flat ⊓ @QuasiCompact
  have hb : Q b := ⟨⟨fieldSpec_surjective f, inferInstance⟩, inferInstance⟩
  exact MorphismProperty.of_isPullback_of_descendsAlong (P := @Smooth) H.flip hb hs

/-- The actual projection of an algebraic field pullback is a closed map. -/
theorem actual_algebraicFieldPullback_isClosedMap [Algebra K L] [Algebra.IsAlgebraic K L]
    (H : IsPullback g p q (Spec.map (CommRingCat.ofHom (algebraMap K L)))) : IsClosedMap g := by
  have hb : IsIntegralHom (Spec.map (CommRingCat.ofHom (algebraMap K L))) :=
    (IsIntegralHom.SpecMap_iff).mpr (algebraMap_isIntegral_iff.mpr
      (Algebra.isAlgebraic_iff_isIntegral.mp (inferInstance : Algebra.IsAlgebraic K L)))
  let : IsIntegralHom g := MorphismProperty.of_isPullback H.flip hb
  exact g.isClosedMap

/-- An actual section of the old ground morphism has a unique lifted point in the field pullback. -/
theorem actual_fieldPullback_eq_rational_point_iff (H : IsPullback g p q b)
    (s : Spec (CommRingCat.of K) ⟶ X) (hs : s ≫ q = 𝟙 _)
    (y : Y) :
    g y = s (IsLocalRing.closedPoint K) ↔
      y = H.lift (b ≫ s) (𝟙 _) (by simp [hs]) (IsLocalRing.closedPoint L) := by
  let t := H.lift (b ≫ s) (𝟙 _) (by simp [hs])
  have ht₁ : t ≫ g = b ≫ s := H.lift_fst _ _ _
  have ht₂ : t ≫ p = 𝟙 _ := H.lift_snd _ _ _
  have hOuter : IsPullback (t ≫ p) b b (s ≫ q) := by
    rw [ht₂, hs]
    exact IsPullback.of_id_fst
  have hIn : IsPullback t b g s := hOuter.of_right ht₁ H.flip
  constructor
  · intro hy
    obtain ⟨w, hw, _⟩ := Scheme.exists_preimage_of_isPullback hIn y (IsLocalRing.closedPoint K) hy
    have hw' : w = IsLocalRing.closedPoint L := Subsingleton.elim _ _
    rw [hw'] at hw
    exact hw.symm
  · intro hy
    have h := congrArg
      (fun v : Spec (CommRingCat.of L) ⟶ X => v (IsLocalRing.closedPoint L)) ht₁
    change g (t (IsLocalRing.closedPoint L)) = s (b (IsLocalRing.closedPoint L)) at h
    have hPoint : b (IsLocalRing.closedPoint L) = IsLocalRing.closedPoint K :=
      Subsingleton.elim _ _
    rw [hPoint] at h
    simpa only [hy] using h

private theorem standardSmooth_away_mul {R S : Type} [CommRing R] [CommRing S]
    (u : R →+* S) (n : ℕ) (x y : S)
    (h : RingHom.IsStandardSmoothOfRelativeDimension n
      ((algebraMap S (Localization.Away x)).comp u)) :
    RingHom.IsStandardSmoothOfRelativeDimension n
      ((algebraMap S (Localization.Away (x * y))).comp u) := by
  let A := Localization.Away x
  let B := Localization.Away (algebraMap S A y)
  let D := Localization.Away (x * y)
  have H : RingHom.IsStandardSmoothOfRelativeDimension n ((algebraMap S B).comp u) := by
    rw [IsScalarTower.algebraMap_eq S A B, RingHom.comp_assoc]
    have hLoc :=
      RingHom.isStandardSmoothOfRelativeDimension_stableUnderCompositionWithLocalizationAway n
    exact hLoc.right B (algebraMap S A y) _ h
  let e : B ≃ₐ[S] D := IsLocalization.algEquiv (Submonoid.powers (x * y)) B D
  have he : algebraMap S D = e.toRingHom.comp (algebraMap S B) := by
    ext a
    exact (e.commutes a).symm
  rw [he, RingHom.comp_assoc]
  exact (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := n)).left _ _ H

private theorem relativeDimension_eq_of_locally {R S : Type} [CommRing R] [CommRing S]
    [Nontrivial S] (u : R →+* S) (n m : ℕ)
    (hn : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n) u)
    (hm : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension m) u) : n = m := by
  obtain ⟨P, hP⟩ := Ideal.exists_maximal S
  let : P.IsMaximal := hP
  have select (d : ℕ) (hd : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension d) u) :
      ∃ a ∉ P, RingHom.IsStandardSmoothOfRelativeDimension d
        ((algebraMap S (Localization.Away a)).comp u) := by
    obtain ⟨s, hs, h⟩ := hd
    by_contra! hWrong
    have hle : Ideal.span s ≤ P := Ideal.span_le.mpr fun a ha =>
      Classical.byContradiction (fun hNot => hWrong a hNot (h a ha))
    exact hP.ne_top (top_unique (hs ▸ hle))
  obtain ⟨a, ha, haS⟩ := select n hn
  obtain ⟨c, hc, hcS⟩ := select m hm
  let D := Localization.Away (a * c)
  have hD : a * c ∈ P.primeCompl := fun h => (hP.isPrime.mem_or_mem h).elim ha hc
  let i : D →+* Localization.AtPrime P := IsLocalization.Away.lift (a * c)
    (IsLocalization.map_units (Localization.AtPrime P) ⟨a * c, hD⟩)
  let : Nontrivial D := i.domain_nontrivial
  let v : R →+* D := (algebraMap S D).comp u
  have hnv : RingHom.IsStandardSmoothOfRelativeDimension n v := standardSmooth_away_mul u n a c haS
  have hmv : RingHom.IsStandardSmoothOfRelativeDimension m v := by
    change RingHom.IsStandardSmoothOfRelativeDimension m
      ((algebraMap S (Localization.Away (a * c))).comp u)
    rw [mul_comm a c]
    exact standardSmooth_away_mul u m c a hcS
  let : Algebra R D := v.toAlgebra
  have rn := @Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential R D _ _ _ _ n hnv
  have rm := @Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential R D _ _ _ _ m hmv
  exact Nat.cast_injective (R := Cardinal) (rn.symm.trans rm)

/-- On a nonempty actual scheme, two smooth relative dimensions coincide. -/
theorem smoothRelativeDimension_eq_of_nonempty {A B : Scheme.{0}}
    (a : A ⟶ B) (z : A) (n m : ℕ)
    (hn : SmoothOfRelativeDimension n a) (hm : SmoothOfRelativeDimension m a) : n = m := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hzU, -⟩ :=
    B.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (a z)) isOpen_univ
  obtain ⟨_, ⟨V, hV, rfl⟩, hzV, hVU⟩ :=
    A.isBasis_affineOpens.exists_subset_of_mem_open hzU (U.2.preimage a.continuous)
  let W : Scheme.{0} := @Scheme.Opens.toScheme A V
  let T : Scheme.{0} := @Scheme.Opens.toScheme B U
  let c := a.resLE U V hVU
  let : IsAffine W := hV
  let : IsAffine T := hU
  let : Nonempty W := ⟨⟨z, hzV⟩⟩
  have hc (d : ℕ) (h : SmoothOfRelativeDimension d a) :
      SmoothOfRelativeDimension d c :=
    IsZariskiLocalAtSource.resLE (P := @SmoothOfRelativeDimension d) hVU h
  have hnr := (HasRingHomProperty.iff_of_isAffine (P := @SmoothOfRelativeDimension n)).mp (hc n hn)
  have hmr := (HasRingHomProperty.iff_of_isAffine (P := @SmoothOfRelativeDimension m)).mp (hc m hm)
  let : Nonempty (⊤ : W.Opens) := ⟨⟨⟨z, hzV⟩, trivial⟩⟩
  let : Nontrivial Γ(W, ⊤) := inferInstance
  exact relativeDimension_eq_of_locally c.appTop.hom n m hnr hmr

/-- The exact smooth relative dimension descends on an actual field pullback. -/
theorem smoothRelativeDimension_of_actual_fieldPullback (H : IsPullback g p q b) (n : ℕ)
    (hp : SmoothOfRelativeDimension n p) : SmoothOfRelativeDimension n q := by
  let := hp
  let : Smooth q := smooth_of_actual_fieldPullback f H (SmoothOfRelativeDimension.smooth n p)
  let : Surjective g := MorphismProperty.of_isPullback H.flip (fieldSpec_surjective f)
  constructor
  intro x
  obtain ⟨U, hU, V, hV, hx, hVU, hStd⟩ :=
    (Smooth.iff_forall_exists_isStandardSmooth (f := q)).mp (inferInstance : Smooth q) x
  let h := (q.appLE U V hVU).hom
  let : Algebra Γ(Spec (CommRingCat.of K), U) Γ(X, V) := h.toAlgebra
  obtain ⟨ι, σ, hσ, hι, ⟨P⟩⟩ := hStd.toAlgebra.out
  let m := P.dimension
  have hStdM : RingHom.IsStandardSmoothOfRelativeDimension m h :=
    P.isStandardSmoothOfRelativeDimension rfl
  let hRes := q.resLE U V hVU
  let : IsAffine (↑U : Scheme) := hU
  let : IsAffine (↑V : Scheme) := hV
  have hm : SmoothOfRelativeDimension m hRes := by
    apply (HasRingHomProperty.iff_of_isAffine (P := @SmoothOfRelativeDimension m)).mpr
    exact ((RingHom.locally_respectsIso
      RingHom.isStandardSmoothOfRelativeDimension_respectsIso).arrow_mk_iso_iff
        (arrowResLEAppIso q U V hVU)).mpr
      (RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso h hStdM)
  let := hm
  have hmV : SmoothOfRelativeDimension m (V.ι ≫ q) := by
    rw [← q.resLE_comp_ι hVU]
    exact add_zero m ▸ (inferInstanceAs (SmoothOfRelativeDimension (m + 0) (hRes ≫ U.ι)))
  let W := pullback V.ι g
  let s : W ⟶ (↑V : Scheme) := pullback.fst V.ι g
  let t : W ⟶ Y := pullback.snd V.ι g
  have hW : IsPullback s t V.ι g := IsPullback.of_hasPullback V.ι g
  have htM : SmoothOfRelativeDimension m (t ≫ p) :=
    MorphismProperty.of_isPullback (hW.paste_vert H) hmV
  have hVOpen : IsOpenImmersion V.ι := inferInstance
  let : IsOpenImmersion t := MorphismProperty.of_isPullback hW hVOpen
  have htN : SmoothOfRelativeDimension n (t ≫ p) := by
    exact zero_add n ▸ (inferInstanceAs (SmoothOfRelativeDimension (0 + n) (t ≫ p)))
  obtain ⟨y, hy⟩ := g.surjective x
  obtain ⟨w, _, _⟩ := Scheme.exists_preimage_of_isPullback hW ⟨x,hx⟩ y hy.symm
  have hmN : m = n := smoothRelativeDimension_eq_of_nonempty (t ≫ p) w m n htM htN
  exact ⟨U, hU, V, hV, hx, hVU, hmN ▸ hStdM⟩

private def smoothPointOpen (p : Y ⟶ Spec (CommRingCat.of L)) : Y.Opens :=
  ⟨{y | SmoothAt p y}, isOpen_iff_forall_mem_open.mpr fun _ hy => by
    obtain ⟨U, j, hj, u, hu, hp⟩ := hy
    let := hj
    refine ⟨Set.range j, ?_, j.isOpenEmbedding.isOpen_range, ⟨u, hu⟩⟩
    rintro _ ⟨v, rfl⟩
    exact ⟨U, j, hj, v, rfl, hp⟩⟩

private theorem smoothPointOpen_smooth (p : Y ⟶ Spec (CommRingCat.of L)) :
    SmoothOfRelativeDimension 1 ((smoothPointOpen p).ι ≫ p) := by
  classical
  let V := smoothPointOpen p
  choose U j hj u hu hp using fun w : V => w.property
  let hOpen (w : V) : IsOpenImmersion (j w) := hj w
  let W (w : V) := V.ι ⁻¹ᵁ (j w).opensRange
  have hCover : ⨆ w, W w = ⊤ := by
    rw [eq_top_iff]
    intro w _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨w, ⟨u w, hu w⟩⟩
  apply (IsZariskiLocalAtSource.iff_of_iSup_eq_top W (P := @SmoothOfRelativeDimension 1)
    hCover).mpr
  intro w
  let t : ↑(W w) ⟶ U w := (V.ι ∣_ (j w).opensRange) ≫ (j w).isoOpensRange.inv
  have ht : t ≫ j w = (W w).ι ≫ V.ι := by simp [t, W]
  let : IsOpenImmersion t := by dsimp only [t]; infer_instance
  let := hp w
  rw [← Category.assoc, ← ht, Category.assoc]
  exact inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (t ≫ j w ≫ p))

/-- An old point with a smooth actual fibre of lifted points has an open
neighbourhood smooth of relative dimension one over the old field. -/
theorem smoothAt_of_algebraicFieldPullback_at_fibre [Algebra K L] [Algebra.IsAlgebraic K L]
    (H : IsPullback g p q (Spec.map (CommRingCat.ofHom (algebraMap K L)))) (x : X)
    (hSmooth : ∀ y, g y = x → SmoothAt p y) : SmoothAt q x := by
  let T := smoothPointOpen p
  have hClosed : IsClosed (g '' (T : Set Y)ᶜ) :=
    actual_algebraicFieldPullback_isClosedMap H _ T.2.isClosed_compl
  let V : X.Opens := ⟨(g '' (T : Set Y)ᶜ)ᶜ, hClosed.isOpen_compl⟩
  have hx : x ∈ V := by
    rintro ⟨y, hy, hgy⟩
    exact hy (hSmooth y hgy)
  let W := g ⁻¹ᵁ V
  have hW : W ≤ T := by
    intro y hy
    by_contra hBad
    exact hy ⟨y, hBad, rfl⟩
  let t : (↑W : Scheme) ⟶ (↑T : Scheme) := Y.homOfLE hW
  have ht : t ≫ T.ι = W.ι := by simp [t]
  let : IsOpenImmersion t := inferInstance
  let : SmoothOfRelativeDimension 1 (T.ι ≫ p) := smoothPointOpen_smooth p
  have hpW : SmoothOfRelativeDimension 1 (W.ι ≫ p) := by
    rw [← ht, Category.assoc]
    exact inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (t ≫ T.ι ≫ p))
  have H' := (isPullback_morphismRestrict g V).paste_vert H
  have hqV : SmoothOfRelativeDimension 1 (V.ι ≫ q) :=
    smoothRelativeDimension_of_actual_fieldPullback (algebraMap K L) H' 1 hpW
  exact ⟨V, V.ι, inferInstance, ⟨x, hx⟩, rfl, hqV⟩

/-- Smoothness of relative dimension one reflects at an original rational
point after an actual algebraic field extension. -/
theorem smoothAt_rational_of_algebraicFieldPullback [Algebra K L] [Algebra.IsAlgebraic K L]
    (H : IsPullback g p q (Spec.map (CommRingCat.ofHom (algebraMap K L))))
    (s : Spec (CommRingCat.of K) ⟶ X) (hs : s ≫ q = 𝟙 _) (y : Y)
    (hy : g y = s (IsLocalRing.closedPoint K)) (hSmooth : SmoothAt p y) :
    SmoothAt q (s (IsLocalRing.closedPoint K)) := by
  apply smoothAt_of_algebraicFieldPullback_at_fibre H
  intro w hw
  let h := actual_fieldPullback_eq_rational_point_iff (algebraMap K L) H s hs
  have hwy : w = y := ((h w).mp hw).trans ((h y).mp hy).symm
  simpa only [hwy] using hSmooth

end WP.Geometry.Prestable


namespace WP.AlgebraicGeometry.MarkedCurves

open WP.Geometry.Prestable

variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable [FiniteDimensional K L] [Algebra.IsSeparable K L]
variable {X Y : Scheme.{0}}
variable {q : X ⟶ Spec (CommRingCat.of K)} {p : Y ⟶ Spec (CommRingCat.of L)} {g : Y ⟶ X}

/-- A common étale node chart above a finite separable field extension
gives a common étale chart at the same original curve point. -/
theorem actualNodeNeighbourhood_of_finiteSeparableFieldPullback
    (H : IsPullback g p q (Spec.map (CommRingCat.ofHom (algebraMap K L))))
    (y : Y) (c : NodeNeighbourhood p y) : Nonempty (NodeNeighbourhood q (g y)) := by
  let f := algebraMap K L
  let b := Spec.map (CommRingCat.ofHom f)
  let d := nodeModelFieldProjection K L f
  let : Algebra.FormallyEtale K L := Algebra.FormallyEtale.of_isSeparable K L
  have hAlg : Algebra.Etale K L := ⟨inferInstance,
    Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  have hb : Etale b := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
    (RingHom.etale_algebraMap.mpr hAlg)
  let : Etale g := MorphismProperty.of_isPullback H.flip hb
  have hD := nodeModelFieldProjection_isPullback K L f
  let : Etale d := MorphismProperty.of_isPullback hD.flip hb
  let := c.curveEtale
  let := c.nodeEtale
  refine ⟨{
    U := c.U
    toCurve := c.toCurve ≫ g
    toNode := c.toNode ≫ d
    curveEtale := inferInstance
    nodeEtale := inferInstance
    point := c.point
    curve_point := by rw [Scheme.Hom.comp_apply, c.curve_point]
    origin_point := (nodeModelFieldProjection_eq_origin_iff K L f _).mpr c.origin_point
    ground_square := ?_ }⟩
  calc
    (c.toCurve ≫ g) ≫ q = (c.toCurve ≫ p) ≫ b := by
      rw [Category.assoc, H.w, Category.assoc]
    _ = (c.toNode ≫ nodeGround L) ≫ b := by rw [c.ground_square]
    _ = (c.toNode ≫ d) ≫ nodeGround K := by
      rw [Category.assoc, Category.assoc, hD.w]

/-- The original local smooth-or-node condition is invariant at a rational
marked point under a finite separable actual field change. -/
theorem actualRationalPoint_smoothOrNodal_iff_finiteSeparableFieldPullback
    (H : IsPullback g p q (Spec.map (CommRingCat.ofHom (algebraMap K L))))
    (s : Spec (CommRingCat.of K) ⟶ X) (hs : s ≫ q = 𝟙 _) (y : Y)
    (hy : g y = s (IsLocalRing.closedPoint K)) :
    (SmoothAt p y ∨ Nonempty (NodeNeighbourhood p y)) ↔
      (SmoothAt q (s (IsLocalRing.closedPoint K)) ∨
        Nonempty (NodeNeighbourhood q (s (IsLocalRing.closedPoint K)))) := by
  constructor
  · intro h
    rcases h with h | h
    · exact Or.inl (smoothAt_rational_of_algebraicFieldPullback H s hs y hy h)
    · obtain ⟨c⟩ := h
      exact Or.inr (hy ▸ actualNodeNeighbourhood_of_finiteSeparableFieldPullback H y c)
  · intro h
    rcases h with h | h
    · exact Or.inl (smoothAt_of_fieldPullback H y (hy.symm ▸ h))
    · obtain ⟨c⟩ := h
      exact Or.inr (actualNodeNeighbourhood_of_fieldPullback (algebraMap K L) H y (hy.symm ▸ c))

/-- The original nodality condition on the whole curve is equivalent after
an actual finite separable change of field. -/
theorem actualAtWorstNodal_iff_finiteSeparableFieldPullback
    (H : IsPullback g p q (Spec.map (CommRingCat.ofHom (algebraMap K L)))) :
    AtWorstNodal p ↔ AtWorstNodal q := by
  classical
  refine ⟨?_, actualAtWorstNodal_of_fieldPullback (algebraMap K L) H⟩
  intro h x
  by_cases hc : ∃ y : Y, g y = x ∧ Nonempty (NodeNeighbourhood p y)
  · obtain ⟨y, hy, ⟨c⟩⟩ := hc
    exact Or.inr (hy ▸ actualNodeNeighbourhood_of_finiteSeparableFieldPullback H y c)
  · left
    apply smoothAt_of_algebraicFieldPullback_at_fibre H x
    intro y hy
    exact (h y).resolve_right (fun hNode => hc ⟨y, hy, hNode⟩)

/-- The prestable data on the original actual geometric fibre descends
from the same fibre after a finite separable field extension. -/
theorem prestableFieldFibre_of_finiteSeparableFieldChange
    {S Z : Scheme.{0}} (a : Z ⟶ S) [IsProper a]
    (y : Spec (CommRingCat.of K) ⟶ S) {genus : ℕ}
    (h : PrestableFieldFibre
      (pullback.snd a (Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ y)) genus) :
    PrestableFieldFibre (pullback.snd a y) genus :=
  prestableFieldFibre_of_algebraicFieldChange a y h
    ((actualAtWorstNodal_iff_finiteSeparableFieldPullback
      (actualFibreFieldProjection_isPullback (L := L) a y)).mp h.nodal)

end WP.AlgebraicGeometry.MarkedCurves
