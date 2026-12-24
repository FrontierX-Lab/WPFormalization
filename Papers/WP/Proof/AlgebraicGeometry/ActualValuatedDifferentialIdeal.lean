import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Valuation.ValuationRing

/-! Differential ideals in a logarithmic frame and regularity at a valuation.
All valuation rings here may have arbitrary rank. -/

noncomputable section
set_option autoImplicit false

open IsLocalRing KaehlerDifferential TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

section Differential

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (δ : Derivation R A A)

/-- The image ideal of the fundamental differential in a specified frame. -/
def actualDifferentialIdeal : Ideal A := Ideal.span (Set.range δ)

private theorem derivativeMem (a : A) : δ a ∈ actualDifferentialIdeal δ :=
  Ideal.subset_span ⟨a, rfl⟩

private theorem idealOfGenerators (S : Type) [CommRing S] [Algebra S A]
    (h : Submodule.span A (Set.range fun b : S => D R A (algebraMap S A b)) = ⊤) :
    Ideal.span (Set.range fun b : S => δ (algebraMap S A b)) =
      LinearMap.range δ.liftKaehlerDifferential := by
  change Submodule.span A (Set.range fun b : S => δ (algebraMap S A b)) = _
  rw [LinearMap.range_eq_map, ← h, Submodule.map_span, ← Set.range_comp]
  apply congrArg (Submodule.span A)
  apply congrArg Set.range
  funext b
  exact (δ.liftKaehlerDifferential_comp_D (algebraMap S A b)).symm

private theorem idealRange :
    actualDifferentialIdeal δ = LinearMap.range δ.liftKaehlerDifferential := by
  have h := idealOfGenerators δ A (by
    change Submodule.span A (Set.range (D R A)) = ⊤
    exact span_range_derivation R A)
  exact h

/-- Once the original coordinate algebra is essentially of finite type,
the image of its derivation has a finite generating set. -/
theorem actualDifferentialIdeal_fg [Algebra.EssFiniteType R A] :
    (actualDifferentialIdeal δ).FG := by
  rw [idealRange]
  exact Submodule.fg_range _

/-- The logarithmic generators on a marked chart and both signed coordinates
on a node chart have this property, with their actual invertible factors. -/
theorem actualDifferentialIdeal_of_eigenvectors (S : Set A)
    (h : ∀ x ∈ S, ∃ u : A, IsUnit u ∧ δ x = u * x)
    (hgen : ∀ a, δ a ∈ Ideal.span S) :
    actualDifferentialIdeal δ ≤ Ideal.span (δ '' (actualDifferentialIdeal δ : Set A)) := by
  have hdiv (J : Ideal A) (x : A) (hx : x ∈ S) (he : δ x ∈ J) : x ∈ J := by
    obtain ⟨u, hu, hux⟩ := h x hx
    obtain ⟨v, hv⟩ := hu.exists_left_inv
    have hm := J.mul_mem_left v he
    rwa [hux, ← mul_assoc, hv, one_mul] at hm
  refine le_trans (b := Ideal.span S) (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨a, rfl⟩
    exact hgen a
  intro x hx
  exact hdiv _ x hx (Ideal.subset_span ⟨x, hdiv _ x hx (derivativeMem δ x), rfl⟩)

variable {E : Type} [CommRing E] [Algebra R E] [Algebra A E] [IsScalarTower R A E]
    [Algebra.FormallyEtale A E] (Δ : Derivation R E E)

private theorem extendedDifferentials (R A E : Type) [CommRing R] [CommRing A] [CommRing E]
    [Algebra R A] [Algebra R E] [Algebra A E] [IsScalarTower R A E]
    [Algebra.FormallyEtale A E] :
    Submodule.span E (Set.range fun b : A => D R E (algebraMap A E b)) = ⊤ := by
  let ψ := fun a : A => (1 : E) ⊗ₜ[A] D R A a
  have hp : Submodule.span E (Set.range ψ) = ⊤ := by
    have he : Set.range ψ = TensorProduct.mk A E Ω[A⁄R] 1 '' Set.range (D R A) :=
      Set.range_comp (TensorProduct.mk A E Ω[A⁄R] 1) (D R A)
    rw [he, ← Submodule.baseChange_span, span_range_derivation, Submodule.baseChange_top]
  let e := tensorKaehlerEquivOfFormallyEtale R A E
  have h : Set.range (fun a : A => D R E (algebraMap A E a)) = e.toLinearMap '' Set.range ψ := by
    rw [← Set.range_comp]
    apply congrArg Set.range
    funext a
    exact e.symm_apply_eq.mp (tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap R A E a)
  rw [h, ← Submodule.map_span, hp, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr e.surjective

/-- Changing to an étale chart and scaling the frame by a unit
extends the original differential ideal. -/
theorem actualDifferentialIdeal_etale (u : E) (hu : IsUnit u)
    (h : ∀ a, Δ (algebraMap A E a) = u * algebraMap A E (δ a)) :
    (actualDifferentialIdeal δ).map (algebraMap A E) = actualDifferentialIdeal Δ := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    apply Ideal.span_le.mpr
    rintro _ ⟨a, rfl⟩
    obtain ⟨v, hv⟩ := hu.exists_left_inv
    have hm := (actualDifferentialIdeal Δ).mul_mem_left v
      (derivativeMem Δ (algebraMap A E a))
    rw [h a, ← mul_assoc, hv, one_mul] at hm
    exact hm
  · rw [idealRange Δ, ← idealOfGenerators Δ A (extendedDifferentials R A E)]
    apply Ideal.span_le.mpr
    rintro _ ⟨a, rfl⟩
    change Δ (algebraMap A E a) ∈ (actualDifferentialIdeal δ).map (algebraMap A E)
    rw [h a]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (derivativeMem δ a))

/-- The differential of the image ideal generates it modulo its square.
The extra square in the descent is precisely the second Leibniz term. -/
theorem actualDifferentialIdeal_descend [Module.FaithfullyFlat A E]
    (u : E) (hu : IsUnit u) (h : ∀ a, Δ (algebraMap A E a) = u * algebraMap A E (δ a))
    (hΔ : actualDifferentialIdeal Δ ≤ Ideal.span (Δ '' (actualDifferentialIdeal Δ : Set E))) :
    let I := actualDifferentialIdeal δ
    I ≤ Ideal.span (δ '' (I : Set A)) ⊔ I * I := by
  intro I
  let f := algebraMap A E
  let J := Ideal.span (δ '' (I : Set A))
  have he : I.map f = actualDifferentialIdeal Δ := actualDifferentialIdeal_etale δ Δ u hu h
  have hd : I.map f ≤ (J ⊔ I * I).map f := by
    rw [Ideal.map_sup, Ideal.map_mul]
    rw [← he] at hΔ
    refine hΔ.trans (Ideal.span_le.mpr ?_)
    rintro _ ⟨b, hb, rfl⟩
    change b ∈ Submodule.span E (f '' (I : Set A)) at hb
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨a, ha, rfl⟩ := hb
      rw [show Δ (f a) = u * f (δ a) from h a]
      exact le_sup_left (a := J.map f)
        ((J.map f).mul_mem_left _ (Ideal.mem_map_of_mem f (Ideal.subset_span ⟨a, ha, rfl⟩)))
    | zero => rw [map_zero]; exact Ideal.zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact Ideal.add_mem _ ha hb
    | smul a b hb ih =>
      rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      refine Ideal.add_mem _ (Ideal.mul_mem_left _ a ih) (Ideal.mem_sup_right ?_)
      exact Ideal.mul_mem_mul hb (he.symm ▸ derivativeMem Δ a)
  exact (Ideal.map_le_iff_le_comap.mp hd).trans
    (Ideal.comap_map_eq_self_of_faithfullyFlat (B := E) (J ⊔ I * I)).le

end Differential

section Gauss

/-- A relative derivative at the Gauss point is divisible by the argument.
Clearing just the base scalar in the unit decomposition suffices. -/
theorem actualGaussDerivative_dvd {V B : Type} [CommRing V] [IsDomain V]
    [CommRing B] [IsDomain B] [Algebra V B] (K L : Type) [Field K] [Field L]
    [Algebra V K] [IsFractionRing V K] [Algebra B L] [IsFractionRing B L]
    [Algebra V L] [Algebra K L] [IsScalarTower V K L] [IsScalarTower V B L]
    (hf : ∀ x : L, ∃ (c : K) (a : B), IsUnit a ∧ algebraMap K L c * algebraMap B L a = x)
    (γ : Derivation V B B) (b : B) : b ∣ γ b := by
  obtain ⟨c, a, ha, he⟩ := hf (algebraMap B L b)
  obtain ⟨v, w, hw, hc⟩ := IsFractionRing.div_surjective V c
  have hwK : algebraMap V K w ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hw
  have ht (r : V) : algebraMap B L (algebraMap V B r) = algebraMap K L (algebraMap V K r) := by
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have hwB : algebraMap V B w ≠ 0 := by
    intro e
    have hu := ht w
    rw [e, map_zero] at hu
    exact hwK ((algebraMap K L).injective (hu.symm.trans (map_zero _).symm))
  have h : algebraMap V B w * b = algebraMap V B v * a := by
    apply IsFractionRing.injective B L
    rw [map_mul, map_mul, ht, ht, ← he, ← mul_assoc, ← map_mul, mul_comm _ c,
      (div_eq_iff hwK).mp hc]
  have hd : algebraMap V B w * γ b = algebraMap V B v * γ a := by
    simpa only [Derivation.leibniz, Derivation.map_algebraMap, smul_eq_mul, mul_zero, add_zero]
      using congrArg γ h
  have hm : γ b * a = b * γ a := by
    apply mul_left_cancel₀ hwB
    rw [← mul_assoc, hd, mul_right_comm, ← h, mul_assoc]
  obtain ⟨u, hu⟩ := ha.exists_right_inv
  exact ⟨γ a * u, by rw [← mul_assoc, ← hm, mul_assoc, hu, mul_one]⟩

/-- An actual generic differential comparison cannot have a pole if the target
image ideal is generated by its derivatives modulo its square. -/
theorem actualValuedDifferential_comparison_integer
    {R A B L : Type} [CommRing R] [CommRing A] [Algebra R A] [Algebra.EssFiniteType R A]
    [CommRing B] [IsDomain B] [ValuationRing B] [Algebra R B] [Field L] [Algebra B L]
    [IsFractionRing B L] (δ : Derivation R A A) (γ : Derivation R B B) (φ : A →+* B)
    (hd : actualDifferentialIdeal δ ≤
      Ideal.span (δ '' (actualDifferentialIdeal δ : Set A)) ⊔
        actualDifferentialIdeal δ * actualDifferentialIdeal δ)
    (hg : ∀ b : B, b ∣ γ b) (hne : ∃ a, γ (φ a) ≠ 0)
    (z : L) (h : ∀ a, algebraMap B L (γ (φ a)) = z * algebraMap B L (φ (δ a))) :
    z ∈ Set.range (algebraMap B L) := by
  by_contra hz
  have hn : z ≠ 0 := fun e => hz ⟨0, (map_zero _).trans e.symm⟩
  obtain ⟨t, ht⟩ := (ValuationRing.isInteger_or_isInteger B z).resolve_left hz
  have ht0 : algebraMap B L t * z = 1 := by rw [ht, inv_mul_cancel₀ hn]
  have htm : t ∈ maximalIdeal B := by
    by_contra hu
    obtain ⟨u, hu⟩ := (notMem_maximalIdeal.mp hu).exists_left_inv
    apply hz
    refine ⟨u, ?_⟩
    calc
      _ = algebraMap B L u * (algebraMap B L t * z) := by rw [ht0, mul_one]
      _ = z := by rw [← mul_assoc, ← map_mul, hu, map_one, one_mul]
  have hδ (a : A) : φ (δ a) = t * γ (φ a) := by
    apply IsFractionRing.injective B L
    rw [map_mul, h, ← mul_assoc, ht0, one_mul]
  let I := actualDifferentialIdeal δ
  let J := I.map φ
  have hj : J ≤ maximalIdeal B := by
    apply Ideal.map_le_iff_le_comap.mpr
    apply Ideal.span_le.mpr
    rintro _ ⟨a, rfl⟩
    change φ (δ a) ∈ maximalIdeal B
    rw [hδ]
    exact Ideal.mul_mem_right _ _ htm
  have hsmall : J ≤ maximalIdeal B * J := by
    have hi := Ideal.map_mono (f := φ) hd
    rw [Ideal.map_sup, Ideal.map_mul] at hi
    refine hi.trans (sup_le ?_ (Ideal.mul_mono hj le_rfl))
    apply Ideal.map_le_iff_le_comap.mpr
    apply Ideal.span_le.mpr
    rintro _ ⟨a, ha, rfl⟩
    change φ (δ a) ∈ maximalIdeal B * J
    rw [hδ]
    refine Ideal.mul_mem_mul htm ?_
    obtain ⟨r, hr⟩ := hg (φ a)
    rw [hr]
    exact J.mul_mem_right _ (Ideal.mem_map_of_mem φ ha)
  have he : J = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal B) J
    (Ideal.FG.map (actualDifferentialIdeal_fg δ) φ) (by rw [Ideal.smul_eq_mul]; exact hsmall)
    (maximalIdeal_le_jacobson ⊥)
  obtain ⟨a, ha⟩ := hne
  have hm : φ (δ a) ∈ J := Ideal.mem_map_of_mem φ (derivativeMem δ a)
  rw [he, Ideal.mem_bot] at hm
  apply ha
  apply IsFractionRing.injective B L
  rw [h, hm, map_zero, mul_zero]

end Gauss

end WP.AlgebraicGeometry.MarkedCurves
