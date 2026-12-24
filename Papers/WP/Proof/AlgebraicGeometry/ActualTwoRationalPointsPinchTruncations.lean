import Papers.WP.Proof.AlgebraicGeometry.ActualTwoRationalPointsPinchPowers

/-! Every truncated neighbourhood of the pinched point is the pullback of
the two actual branch truncations over their common residue field. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.AlgebraicGeometry

variable {K B : Type} [Field K] [CommRing B] [Algebra K B] (f g : B →ₐ[K] K)

private abbrev R := f.equalizer g
private abbrev J (u : B →ₐ[K] K) := RingHom.ker u.toRingHom
private abbrev I := J f ⊓ J g
private abbrev m := (I f g).comap (algebraMap (R f g) B)

private theorem pair_separates (h : f ≠ g) : J f ⊔ J g = ⊤ := by
  obtain ⟨b, hb⟩ := DFunLike.ne_iff.mp h
  let a := algebraMap K B (g b - f b)⁻¹ * (b - algebraMap K B (f b))
  have hf : f a = 0 := by
    simp only [a, map_mul, map_sub, AlgHom.commutes, Algebra.algebraMap_self,
      RingHom.id_apply, sub_self, mul_zero]
  have hg : g a = 1 := by
    simp only [a, map_mul, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
    exact inv_mul_cancel₀ (sub_ne_zero.mpr hb.symm)
  have ha : a ∈ J f := hf
  have ha' : 1 - a ∈ J g := by
    change g (1 - a) = 0
    rw [map_sub, map_one, hg, sub_self]
  have haSum : a + (1 - a) = (1 : B) := by abel
  rw [Ideal.eq_top_iff_one, ← haSum]
  have hLeft : J f ≤ J f ⊔ J g := le_sup_left
  have hRight : J g ≤ J f ⊔ J g := le_sup_right
  exact Ideal.add_mem _ (hLeft ha) (hRight ha')

private theorem pair_pow (h : f ≠ g) (n : ℕ) : (I f g) ^ n = J f ^ n ⊓ J g ^ n := by
  let hTop := pair_separates f g h
  change (J f ⊓ J g) ^ n = _
  rw [← Ideal.mul_eq_inf_of_coprime hTop, mul_pow,
    Ideal.mul_eq_inf_of_coprime (Ideal.pow_sup_pow_eq_top hTop)]

private def branchQuotientIso (h : f ≠ g) (n : ℕ) :
    (B ⧸ (I f g) ^ n) ≃+* (B ⧸ J f ^ n) × (B ⧸ J g ^ n) :=
  (Ideal.quotEquivOfEq (pair_pow f g h n)).trans
    (Ideal.quotientInfEquivQuotientProd _ _ (Ideal.isCoprime_iff_codisjoint.mpr
      (codisjoint_iff.mpr (Ideal.pow_sup_pow_eq_top (pair_separates f g h)))))

private theorem branchQuotient_mk (h : f ≠ g) (n : ℕ) (b : B) :
    branchQuotientIso f g h n (Ideal.Quotient.mk _ b) =
      (Ideal.Quotient.mk _ b, Ideal.Quotient.mk _ b) := by
  apply Prod.ext
  · simp [branchQuotientIso]
  · simp [branchQuotientIso]

/-- The residue map on the actual truncation of one branch at the chosen rational point. -/
def actualPinchBranchResidue (u : B →ₐ[K] K) (n : ℕ) : B ⧸ J u ^ (n + 1) →+* K :=
  Ideal.Quotient.lift _ u.toRingHom (fun _ h ↦ Ideal.pow_le_self (Nat.succ_ne_zero n) h)

private abbrev branches (n : ℕ) := (B ⧸ J f ^ (n + 1)) × (B ⧸ J g ^ (n + 1))
private abbrev left (n : ℕ) :=
  (actualPinchBranchResidue f n).comp (RingHom.fst (B ⧸ J f ^ (n + 1)) (B ⧸ J g ^ (n + 1)))
private abbrev right (n : ℕ) :=
  (actualPinchBranchResidue g n).comp (RingHom.snd (B ⧸ J f ^ (n + 1)) (B ⧸ J g ^ (n + 1)))

/-- The residue-compatible pair of branch truncations is the actual quotient
of the affine pinching algebra by the corresponding conductor power. -/
def actualTwoRationalPointsPinchTruncationIso (h : f ≠ g) (n : ℕ) :
    (R f g ⧸ (m f g) ^ (n + 1)) ≃+* ((left f g n).eqLocus (right f g n)) := by
  let e := branchQuotientIso f g h (n + 1)
  have h₁ := (twoRationalPointsPinch_pow_comap f g (n + 1)).ge
  let q : R f g ⧸ (m f g) ^ (n + 1) →+* B ⧸ (I f g) ^ (n + 1) :=
    Ideal.quotientMap _ (algebraMap (R f g) B) h₁
  let v := e.toRingHom.comp q
  have hv (a : R f g) : v (Ideal.Quotient.mk _ a) =
        (Ideal.Quotient.mk _ (a : B), Ideal.Quotient.mk _ (a : B)) := by
    change e (q (Ideal.Quotient.mk _ a)) = _
    rw [Ideal.quotientMap_mk]
    exact branchQuotient_mk f g h (n + 1) a
  let j := v.codRestrict ((left f g n).eqLocus (right f g n)) (fun a ↦ by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
    change left f g n (v (Ideal.Quotient.mk _ b)) = right f g n (v (Ideal.Quotient.mk _ b))
    rw [hv]
    exact b.property)
  refine RingEquiv.ofBijective j ⟨?_, ?_⟩
  · intro a b hab
    exact twoRationalPointsPinch_quotient_map_injective f g (n + 1)
      (e.injective (congrArg Subtype.val hab))
  · intro y
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (e.symm (y : branches f g n))
    have he : (Ideal.Quotient.mk _ b, Ideal.Quotient.mk _ b) = (y : branches f g n) :=
      (branchQuotient_mk f g h (n + 1) b).symm.trans
        ((congrArg e hb).trans (e.apply_symm_apply y))
    have h₀ : f b = g b := by
      have hy : left f g n y = right f g n y := y.property
      rw [← he] at hy
      exact hy
    refine ⟨Ideal.Quotient.mk _ ⟨b, h₀⟩, Subtype.ext ?_⟩
    exact (hv ⟨b, h₀⟩).trans he

set_option maxHeartbeats 1700000 in
-- Keep the degree-specific conductor quotient and branch quotient explicit.
/-- On an original function the truncation equivalence takes the two actual branch reductions. -/
theorem actualTwoRationalPointsPinchTruncationIso_mk (h : f ≠ g) (n : ℕ) (a : R f g) :
    (actualTwoRationalPointsPinchTruncationIso f g h n (Ideal.Quotient.mk _ a)).val =
      (Ideal.Quotient.mk _ (a : B), Ideal.Quotient.mk _ (a : B)) := by
  have h₁ := (twoRationalPointsPinch_pow_comap f g (n + 1)).ge
  let q : R f g ⧸ (m f g) ^ (n + 1) →+* B ⧸ (I f g) ^ (n + 1) :=
    Ideal.quotientMap _ (algebraMap (R f g) B) h₁
  change branchQuotientIso f g h (n + 1) (q (Ideal.Quotient.mk _ a)) = _
  rw [show q (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (a : B) from rfl]
  exact branchQuotient_mk f g h (n + 1) a

private abbrev reduction {S : Type} [CommRing S] (J : Ideal S) {d e : ℕ} (hde : d ≤ e) :
    S ⧸ J ^ (e + 1) →+* S ⧸ J ^ (d + 1) :=
  Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.succ_le_succ hde))

/-- The branch equivalences commute with every actual truncation map. -/
theorem actualTwoRationalPointsPinchTruncationIso_factor (h : f ≠ g) {d e : ℕ}
    (hde : d ≤ e) (a : R f g ⧸ (m f g) ^ (e + 1)) :
    (actualTwoRationalPointsPinchTruncationIso f g h d (reduction (m f g) hde a)).val =
      (reduction (J f) hde (actualTwoRationalPointsPinchTruncationIso f g h e a).val.1,
        reduction (J g) hde (actualTwoRationalPointsPinchTruncationIso f g h e a).val.2) := by
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
  simp only [reduction, Ideal.Quotient.factor_mk, actualTwoRationalPointsPinchTruncationIso_mk]

end WP.AlgebraicGeometry
