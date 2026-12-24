import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneTripleTransport

/-! Simultaneous degree-five, six and eight frames for the graded determinants
at every complex point of an arbitrary stable marked family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

variable {R : Type} [CommRing R] {a b d g k m n r s t l : ℕ}
    {F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}

structure High {S : Scheme.{0}} (G : StableMarkedCurveFamily S g n) where
  d₅ : ℕ
  d₆ : ℕ
  d₈ : ℕ
  five : PowerFrame G 5 d₅
  six : PowerFrame G 6 d₆
  eight : PowerFrame G 8 d₈

theorem high_bases (f : R →+* ℂ) (h : ActualStablePowerPresentations F 2) :
    ∃ s : R, f s ≠ 0 ∧ Nonempty (OpenBasis F s 5) ∧ Nonempty (OpenBasis F s 6) ∧
      Nonempty (OpenBasis F s 8) := by
  obtain ⟨a,ha,i,x,hx⟩ := exists_localBasis (d := 5) f h (by decide)
  obtain ⟨b,hb,j,y,hy⟩ := exists_localBasis (d := 6) f h (by decide)
  obtain ⟨c,hc,k,z,hz⟩ := exists_localBasis (d := 8) f h (by decide)
  exact ⟨a * b * c,by rw [map_mul,map_mul]; exact mul_ne_zero (mul_ne_zero ha hb) hc,
    ⟨⟨i,x,hx.mono (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)⟩⟩,
    ⟨⟨j,y,hy.mono (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)⟩⟩,
    ⟨⟨k,z,hz.mono (dvd_mul_left _ _)⟩⟩⟩

local notation "ground" => Spec (CommRingCat.of ℂ)

theorem high_near [Algebra ℂ R] (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
    (hr : 2 < 2 * g + n) (z : ground ⟶ Spec (CommRingCat.of R)) :
    ∃ (a : R) (s : Localization.Away a)
      (w : ground ⟶ Spec (CommRingCat.of (Localization.Away s))),
      w ≫ Spec.algebraMap (Localization.Away a) (Localization.Away s) ≫
        Spec.algebraMap R (Localization.Away a) = z ∧
      Nonempty (High (cartesianStableFamily F
        (Spec.algebraMap (Localization.Away a) (Localization.Away s) ≫
          Spec.algebraMap R (Localization.Away a)))) := by
  let x := IsLocalRing.closedPoint ℂ
  obtain ⟨a,ha,hA⟩ :=
    exists_actualStableComplexPower_principalOpenUniformIdempotents F hr (z x)
  have hu : IsUnit ((Spec.preimage z).hom a) := by
    apply isUnit_iff_ne_zero.mpr
    intro he
    apply ha
    have hm : (Spec.preimage z).hom a ∈ x.asIdeal := he.symm ▸ x.asIdeal.zero_mem
    rw [← Spec.map_preimage z]
    exact hm
  obtain ⟨u,hu⟩ := point_away z a hu
  obtain ⟨s,hs,⟨i⟩,⟨j⟩,⟨k⟩⟩ := high_bases (Spec.preimage u).hom hA
  obtain ⟨w,hw⟩ := point_away u s (isUnit_iff_ne_zero.mpr hs)
  let p := Spec.algebraMap (Localization.Away a) (Localization.Away s)
  let q := Spec.algebraMap R (Localization.Away a)
  have hp : IsUnit ((Spec.preimage p).hom s) := by
    unfold p Spec.algebraMap
    rw [Spec.preimage_map]
    exact IsLocalization.Away.algebraMap_isUnit s
  let e := (direct F q p).symm
  exact ⟨a,s,w,by rw [← Category.assoc, hw, hu],
    ⟨⟨_,_,_,(i.test.frameOn p hp).move e,(j.test.frameOn p hp).move e,
      (k.test.frameOn p hp).move e⟩⟩⟩

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol
