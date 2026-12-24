import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor

/-! Actual affine chart pullback when the denominator of a homogeneous
localization is multiplied by a unit of degree zero. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory HomogeneousIdeal HomogeneousLocalization

namespace WP.AlgebraicGeometry.MarkedCurves

universe u

variable {A B σ τ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]

/-- The map from the original affine ring to the chart with a unit-scaled
denominator is injective. -/
theorem homogeneousAway_awayMap_injective_of_unit
    {d : ℕ} {z q : B} (hz : z ∈ ℬ d) (hd : 0 < d)
    (c : ℬ 0) (hc : IsUnit c) (hZ : q = z * (c : B)) :
    Function.Injective (awayMap ℬ c.property hZ) := by
  let : Algebra (Away ℬ z) (Away ℬ q) := (awayMap ℬ c.property hZ).toAlgebra
  let : IsLocalization.Away (Away.isLocalizationElem hz c.property) (Away ℬ q) :=
    Away.isLocalization_mul hz c.property hZ hd.ne'
  have hScalar : Away.isLocalizationElem hz c.property =
      fromZeroRingHom ℬ (Submonoid.powers z) (c ^ d) := by
    apply HomogeneousLocalization.val_injective
    change Localization.mk ((c : B) ^ d) ⟨z ^ 0, _⟩ =
      Localization.mk (↑(c ^ d) : B) 1
    have hPow : (↑(c ^ d) : B) = (c : B) ^ d := by
      simpa only [SetLike.GradeZero.algebraMap_apply] using
        map_pow (algebraMap (ℬ 0) B) c d
    have hOne : (⟨z ^ 0, ⟨0, rfl⟩⟩ : Submonoid.powers z) = 1 :=
      Subtype.ext (pow_zero z)
    rw [hPow, hOne]
  have hUnit : IsUnit (Away.isLocalizationElem hz c.property) := by
    rw [hScalar]
    exact (hc.pow d).map (fromZeroRingHom ℬ (Submonoid.powers z))
  change Function.Injective (algebraMap (Away ℬ z) (Away ℬ q))
  exact (IsLocalization.atUnit (Away ℬ z) (Away ℬ q) _ hUnit).injective

variable (f : 𝒜 →+*ᵍ ℬ) (hf : ℬ₊ ≤ 𝒜₊.map f)

/-- A ring hom defining the actual chart restriction agrees with the
canonical homogeneous-localization map after the change of denominator. -/
theorem gradedChart_pullback_awayMap
    {d : ℕ} {s : A} {z : B} (hs : s ∈ 𝒜 d) (hz : z ∈ ℬ d) (hd : 0 < d)
    (c : ℬ 0) (hZ : f s = z * (c : B)) (r : Away 𝒜 s →+* Away ℬ z)
    (h : Spec.map (CommRingCat.ofHom r) ≫ Proj.awayι 𝒜 s hs hd =
      Proj.awayι ℬ z hz hd ≫ Proj.map f hf) :
    (awayMap ℬ c.property hZ).comp r = Away.map f s := by
  let m := awayMap ℬ c.property hZ
  have hChart : Spec.map (CommRingCat.ofHom m) ≫ Proj.awayι ℬ z hz hd =
      Proj.awayι ℬ (f s) (f.map_mem hs) hd := by
    simpa only [m, Nat.add_zero] using
      (Proj.SpecMap_awayMap_awayι (𝒜 := ℬ) hz hd c.property hZ)
  have hMap : Spec.map (CommRingCat.ofHom (m.comp r)) ≫ Proj.awayι 𝒜 s hs hd =
      Spec.map (CommRingCat.ofHom (Away.map f s)) ≫ Proj.awayι 𝒜 s hs hd := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, h,
      ← Category.assoc, hChart, Proj.awayι_comp_map f hf hd s hs]
  have hSpec := (cancel_mono (Proj.awayι 𝒜 s hs hd)).mp hMap
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective hSpec)

/-- The actual pullback of one degree-one fraction reads as its original
fraction multiplied by the ratio of the two degree-zero factors. -/
theorem gradedChart_pullback_fraction
    {s a : A} {z b : B} (hs : s ∈ 𝒜 1) (ha : a ∈ 𝒜 1)
    (hz : z ∈ ℬ 1) (hb : b ∈ ℬ 1) (c ω δ : ℬ 0) (hc : IsUnit c)
    (hZ : f s = z * (c : B)) (hA : f a = (δ : B) * b)
    (hRatio : (ω : B) * (c : B) = (δ : B)) (r : Away 𝒜 s →+* Away ℬ z)
    (h : Spec.map (CommRingCat.ofHom r) ≫ Proj.awayι 𝒜 s hs Nat.zero_lt_one =
      Proj.awayι ℬ z hz Nat.zero_lt_one ≫ Proj.map f hf) :
    r (Away.mk 𝒜 hs 1 a (by simpa using ha)) =
      fromZeroRingHom ℬ (Submonoid.powers z) ω * Away.mk ℬ hz 1 b (by simpa using hb) := by
  let a' := Away.mk 𝒜 hs 1 a (by simpa using ha)
  let b' := Away.mk ℬ hz 1 b (by simpa using hb)
  let m := awayMap ℬ c.property hZ
  have hComp := gradedChart_pullback_awayMap f hf hs hz Nat.zero_lt_one c hZ r h
  have hMapped : m (r a') = Away.map f s a' := RingHom.congr_fun hComp a'
  apply homogeneousAway_awayMap_injective_of_unit hz Nat.zero_lt_one c hc hZ
  change m (r a') = m (fromZeroRingHom ℬ (Submonoid.powers z) ω * b')
  rw [hMapped, map_mul, show m (fromZeroRingHom ℬ (Submonoid.powers z) ω) =
    fromZeroRingHom ℬ (Submonoid.powers (f s)) ω from awayMap_fromZeroRingHom ..]
  apply HomogeneousLocalization.val_injective
  dsimp only [a', b', m]
  simp only [Away.map_mk, awayMap_mk, HomogeneousLocalization.val_mul, Away.val_mk]
  change (Localization.mk (f a) ⟨(f s) ^ 1, _⟩ : Localization.Away (f s)) =
    Localization.mk (ω : B) 1 * Localization.mk (b * (c : B) ^ 1) ⟨(f s) ^ 1, _⟩
  have hNum : (ω : B) * (b * (c : B)) = f a := by
    calc
      _ = ((ω : B) * (c : B)) * b := by ac_rfl
      _ = f a := by rw [hRatio, hA]
  simp only [Localization.mk_mul, one_mul, pow_one, hNum]

end WP.AlgebraicGeometry.MarkedCurves
