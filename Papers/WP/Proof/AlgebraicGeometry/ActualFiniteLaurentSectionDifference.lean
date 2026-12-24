import Papers.WP.Proof.AlgebraicGeometry.ActualLaurentModulePositiveDifference

/-! Eventual Laurent splitting for the literal section maps of two affine charts. -/

noncomputable section
set_option autoImplicit false

open LaurentPolynomial

namespace WP.AlgebraicGeometry.ProjectiveH1

variable {K A B C : Type} [CommRing K] [CommRing A] [CommRing B] [CommRing C]

/-- Opposite polynomial localizations into a finite Laurent algebra have
surjective differences for every sufficiently large positive transition. -/
theorem exists_actualFiniteLaurentSectionDifference
    (φ : LaurentPolynomial K →+* C) (hφ : φ.Finite)
    (p : A →+* C) (q : B →+* C)
    (hpC : ∀ k, φ (LaurentPolynomial.C k) ∈ Set.range p)
    (hqC : ∀ k, φ (LaurentPolynomial.C k) ∈ Set.range q)
    (hpT : φ (T (-1)) ∈ Set.range p) (hqT : φ (T 1) ∈ Set.range q)
    (hp : ∀ z : C, ∃ n : ℕ, φ (T (-(n : ℤ))) * z ∈ Set.range p)
    (hq : ∀ z : C, ∃ n : ℕ, φ (T (n : ℤ)) * z ∈ Set.range q) :
    ∃ bound : ℕ, ∀ d ≥ bound, ∀ z : C, ∃ a : A, ∃ b : B,
      q b - φ (T (d : ℤ)) * p a = z := by
  let : Algebra (LaurentPolynomial K) C := φ.toAlgebra
  let : Algebra K C := (φ.comp LaurentPolynomial.C).toAlgebra
  let : IsScalarTower K (LaurentPolynomial K) C := IsScalarTower.of_algebraMap_eq fun k => by
    change φ (LaurentPolynomial.C k) = φ (algebraMap K (LaurentPolynomial K) k)
    rw [LaurentPolynomial.C_eq_algebraMap]
  let : Module.Finite (LaurentPolynomial K) C := hφ
  let P : Subalgebra K C := { p.range with algebraMap_mem' := hpC }
  let Q : Subalgebra K C := { q.range with algebraMap_mem' := hqC }
  have hPunit : φ (T (-1)) ∈ P := hpT
  have hQunit : φ (T 1) ∈ Q := hqT
  obtain ⟨bound, hbound⟩ := exists_actualLaurentModulePositiveDifference
    Q.toSubmodule P.toSubmodule
    (fun z hz => Q.mul_mem hQunit hz) (fun z hz => P.mul_mem hPunit hz) hq hp
  refine ⟨bound, fun d hd z => ?_⟩
  have hz : z ∈ Q.toSubmodule ⊔ P.toSubmodule.map (actualLaurentModuleShift (d : ℤ)) :=
    hbound d hd ▸ Submodule.mem_top
  obtain ⟨x, hx, y, ⟨w, hw, hwy⟩, hEq⟩ := Submodule.mem_sup.mp hz
  obtain ⟨b, hb⟩ : x ∈ Set.range q := hx
  obtain ⟨a, ha⟩ : w ∈ Set.range p := hw
  change φ (T (d : ℤ)) * w = y at hwy
  refine ⟨-a, b, ?_⟩
  rw [map_neg, mul_neg, sub_neg_eq_add, ha, hb, hwy, hEq]

end WP.AlgebraicGeometry.ProjectiveH1
