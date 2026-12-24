import Papers.WP.Proof.AlgebraicGeometry.ActualDelignePrincipalPowerFrame

/-! A genuine principal neighbourhood supports simultaneous bases for degrees two to four. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

variable {R T D : Type} [CommRing R] [CommRing T] [CommRing D]
variable {S W : Scheme.{0}} {g n d r : ℕ}

local notation "ground" => Spec (CommRingCat.of ℂ)

theorem point_away (z : ground ⟶ Spec (CommRingCat.of R)) (s : R)
    (h : IsUnit ((Spec.preimage z).hom s)) :
    ∃ w : ground ⟶ Spec (CommRingCat.of (Localization.Away s)),
      w ≫ Spec.algebraMap R (Localization.Away s) = z := by
  let a : Localization.Away s →+* ℂ := IsLocalization.Away.lift
    (g := (Spec.preimage z).hom) s h
  refine ⟨Spec.map (CommRingCat.ofHom a),?_⟩
  change Spec.map _ ≫ Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away s))) = _
  rw [← Spec.map_comp]
  refine Eq.trans ?_ (Spec.map_preimage z)
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact IsLocalization.Away.lift_comp s h

theorem stable_triple_near [Algebra ℂ R]
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n) (hr : 2 < 2 * g + n)
    (z : ground ⟶ Spec (CommRingCat.of R)) :
    ∃ (a : R) (s : Localization.Away a)
      (w : ground ⟶ Spec (CommRingCat.of (Localization.Away s))),
      w ≫ Spec.algebraMap (Localization.Away a) (Localization.Away s) ≫
        Spec.algebraMap R (Localization.Away a) = z ∧
      ∀ d, 2 ≤ d → d ≤ 4 → ∃ (r : ℕ) (u : Fin r → ringOf
        (cartesianStableFamily F (Spec.algebraMap R (Localization.Away a)))),
        LocalBasis (cartesianStableFamily F (Spec.algebraMap R (Localization.Away a))) d s u := by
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
  obtain ⟨s,hs,hb⟩ := exists_localTriple (Spec.preimage u).hom hA
  obtain ⟨w,hw⟩ := point_away u s (isUnit_iff_ne_zero.mpr hs)
  exact ⟨a,s,w,by rw [← Category.assoc, hw, hu],hb⟩

end WP.AlgebraicGeometry.MarkedCurves.Deligne
