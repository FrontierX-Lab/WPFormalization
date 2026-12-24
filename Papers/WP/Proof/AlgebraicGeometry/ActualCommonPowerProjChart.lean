import Papers.WP.Proof.AlgebraicGeometry.ActualGradedChartMorphism
import Mathlib.RingTheory.EssentialFiniteness

/-! On a finite-type homogeneous chart a single sufficiently divisible
degree provides all affine coordinates and determines the pullback
of regular functions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory HomogeneousLocalization HomogeneousIdeal

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
  {G : ℕ → Submodule R A} [GradedAlgebra G] {d : ℕ} {s : A}

private theorem extendFraction (hs : s ∈ G d) {k l : ℕ} (hl : k ≤ l)
    {a : A} (ha : a ∈ G (k • d)) :
    ∃ b hb, Away.mk G hs l b hb = Away.mk G hs k a ha := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hl
  have hb : a * s ^ n ∈ G ((k + n) • d) := by
    rw [add_smul]
    exact SetLike.mul_mem_graded ha (SetLike.pow_mem_graded n hs)
  refine ⟨a * s ^ n, hb, ?_⟩
  apply HomogeneousLocalization.val_injective
  rw [Away.val_mk, Away.val_mk, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, pow_add]
  ac_rfl

/-- Each sufficiently large common denominator gives finitely many
ratios of homogeneous elements generating the chart algebra. -/
theorem exists_actualProjChart_generatingRatios (hs : s ∈ G d) (q : R →+* Away G s)
    (ht : q.FiniteType) :
    letI := q.toAlgebra
    ∃ m : ℕ, ∀ k, m ≤ k → ∃ (ι : Type) (_ : Finite ι) (v : ι → G (k • d)),
      Function.Surjective (MvPolynomial.aeval (R := R)
        (fun i => Away.mk G hs k (v i).val (v i).property)) := by
  classical
  let := q.toAlgebra
  have h : Algebra.FiniteType R (Away G s) := ht
  obtain ⟨t, ht'⟩ := h.out
  choose n a ha he using Away.mk_surjective G hs
  refine ⟨t.sup n, ?_⟩
  intro k hk
  choose b hb hfrac using fun i : t =>
    extendFraction hs ((Finset.le_sup (f := n) i.property).trans hk) (ha i)
  refine ⟨t, inferInstance, fun i => ⟨b i, hb i⟩, ?_⟩
  let y (i : t) := Away.mk G hs k (b i) (hb i)
  have hxy : Set.range y = (t : Set (Away G s)) := by
    have hy : y = (Subtype.val : t → Away G s) := funext fun i => (hfrac i).trans (he i)
    rw [hy, Subtype.range_coe]
  change Function.Surjective (MvPolynomial.aeval (R := R) y)
  rw [← Set.range_eq_univ, ← AlgHom.coe_range, MvPolynomial.aeval_range, hxy, ht']
  rfl

/-- One common denominator works on the full finite generating set.
The codomain of the two maps can be chosen after the exponent. -/
theorem exists_actualProjChart_commonDenominator (hs : s ∈ G d) (q : R →+* Away G s)
    (h : q.FiniteType) :
    ∃ m : ℕ, ∀ k, m ≤ k → ∀ {B : Type} [CommRing B] (f g : Away G s →+* B),
      f.comp q = g.comp q →
      (∀ a ha, f (Away.mk G hs k a ha) = g (Away.mk G hs k a ha)) → f = g := by
  classical
  let t := h.essFiniteType
  choose n a ha he using Away.mk_surjective G hs
  refine ⟨t.finset.sup n, ?_⟩
  intro k hk B _ f g hq hagree
  apply t.ext hq
  intro x hx
  obtain ⟨b, hb, heq⟩ := extendFraction hs ((Finset.le_sup (f := n) hx).trans hk) (ha x)
  rw [← he x, ← heq]
  exact hagree b hb

variable {B σ : Type} [CommRing B] [SetLike σ B] [AddSubgroupClass σ B]
    {H : ℕ → σ} [GradedRing H]

omit [GradedAlgebra G] [AddSubgroupClass σ B] [GradedRing H] in
private theorem splitPower (f : G →+*ᵍ H) (k : ℕ) {z : B} (h : f (s ^ (k + 1)) = z) :
    z = f s * f s ^ k := by rw [← h, map_pow, pow_succ']

private def restriction (hs : s ∈ G d) (f : G →+*ᵍ H) (k : ℕ) (z : B)
    (h : f (s ^ (k + 1)) = z) : Away G s →+* Away H z :=
  (awayMap H (SetLike.pow_mem_graded k (f.map_mem hs)) (splitPower f k h)).comp (Away.map f s)

private theorem restriction_proj (hs : s ∈ G d) (hd : 0 < d) (f : G →+*ᵍ H)
    {p : Proj H ⟶ Proj G} (hf : ActualGradedChartMorphism f p)
    (k : ℕ) (z : B) (h : f (s ^ (k + 1)) = z)
    (hz : z ∈ H (d + k • d)) :
    Proj.awayι H z hz (hd.trans_le (Nat.le_add_right _ _)) ≫ p =
      Spec.map (CommRingCat.ofHom (restriction hs f k z h)) ≫ Proj.awayι G s hs hd := by
  have hsf : f s ∈ H d := f.map_mem hs
  rw [← Proj.SpecMap_awayMap_awayι H hsf hd
    (SetLike.pow_mem_graded k hsf) (splitPower f k h),
    Category.assoc, hf.chart s hs hd, ← Spec.map_comp_assoc]
  rfl

private theorem restriction_val (hs : s ∈ G d) (f : G →+*ᵍ H) (k : ℕ) (z : B)
    (h : f (s ^ (k + 1)) = z) (a : A) (ha : a ∈ G ((k + 1) • d)) :
    (restriction hs f k z h (Away.mk G hs (k + 1) a ha)).val =
      Localization.mk (f a * z ^ k) (⟨z ^ (k + 1), by use k + 1⟩ : Submonoid.powers z) := by
  have he : (f s ^ k) ^ (k + 1) = z ^ k := by
    rw [← h, map_pow, ← pow_mul, ← pow_mul, Nat.mul_comm]
  simp only [restriction, RingHom.comp_apply, Away.map_mk, awayMap_mk, Away.val_mk]
  change Localization.mk (f a * (f s ^ k) ^ (k + 1))
    (⟨z ^ (k + 1), by use k + 1⟩ : Submonoid.powers z) = _
  rw [he]

private theorem restriction_scalar (hs : s ∈ G d) (f : G →+*ᵍ H) (k : ℕ) (z : B)
    (h : f (s ^ (k + 1)) = z) (x : G 0) :
    (restriction hs f k z h (fromZeroRingHom G _ x)).val =
      algebraMap B (Localization (Submonoid.powers z)) (f x.val) := by
  have hx : x.val ∈ G ((0 : ℕ) • d) := by rw [zero_smul]; exact x.property
  have h₀ : fromZeroRingHom G (Submonoid.powers s) x = Away.mk G hs 0 x.val hx := by
    apply HomogeneousLocalization.val_injective
    simp [fromZeroRingHom, Away.val_mk]
  rw [h₀]
  simp [restriction, Away.map_mk, awayMap_mk, Away.val_mk]
  rfl

/-- On the original basic open, agreement in just one large multiple
of the chart degree suffices. Lower homogeneous pieces may differ. -/
theorem exists_actualProjChart_commonPower (hs : s ∈ G d) (hd : 0 < d)
    (ht : ((fromZeroRingHom G (Submonoid.powers s)).comp (algebraMap R (G 0))).FiniteType) :
    ∃ m : ℕ, ∀ k, m ≤ k →
      ∀ {C τ : Type} [CommRing C] [SetLike τ C] [AddSubgroupClass τ C]
        {J : ℕ → τ} [GradedRing J] (f g : G →+*ᵍ J)
        {p q : Proj J ⟶ Proj G}
        (_ : ActualGradedChartMorphism f p) (_ : ActualGradedChartMorphism g q),
        (∀ r, f (algebraMap R A r) = g (algebraMap R A r)) →
        (∀ a ∈ G ((k + 1) • d), f a = g a) →
        Proj.awayι J (f (s ^ (k + 1))) (f.map_mem (SetLike.pow_mem_graded (k + 1) hs))
          (by rw [smul_eq_mul]; exact Nat.mul_pos (Nat.succ_pos k) hd) ≫ p =
        Proj.awayι J (f (s ^ (k + 1))) (f.map_mem (SetLike.pow_mem_graded (k + 1) hs))
          (by rw [smul_eq_mul]; exact Nat.mul_pos (Nat.succ_pos k) hd) ≫ q := by
  obtain ⟨m, hm⟩ := exists_actualProjChart_commonDenominator hs _ ht
  refine ⟨m, ?_⟩
  intro k hk C τ _ _ _ J _ f g p q hf hg hR h
  let z := f (s ^ (k + 1))
  have hg' : g (s ^ (k + 1)) = z := (h _ (SetLike.pow_mem_graded _ hs)).symm
  have he : restriction hs f k z rfl = restriction hs g k z hg' := by
    apply hm (k + 1) (hk.trans (Nat.le_succ _))
    · apply RingHom.ext
      intro r
      apply HomogeneousLocalization.val_injective
      simp only [RingHom.comp_apply, restriction_scalar]
      exact congrArg (algebraMap C (Localization (Submonoid.powers z))) (hR r)
    · intro a ha
      apply HomogeneousLocalization.val_injective
      rw [restriction_val, restriction_val, h a ha]
  have hzd : (k + 1) • d = d + k • d := by rw [add_smul, one_smul, add_comm]
  have hz : z ∈ J (d + k • d) := hzd ▸ f.map_mem (SetLike.pow_mem_graded (k + 1) hs)
  have hw := restriction_proj hs hd f hf k z rfl hz
  rw [he, ← restriction_proj hs hd g hg k z hg' hz] at hw
  exact hw

end WP.AlgebraicGeometry.MarkedCurves
