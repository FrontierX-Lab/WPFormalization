import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceGenericChange
/-! Normality and dimension after restricting the generic covering algebra. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Function TensorProduct

open scoped nonZeroDivisors

namespace WP.AlgebraicGeometry.MarkedCurves.BranchTrace

variable {A R U S B : Type} [CommRing A] [CommRing R] [CommRing S] [CommRing U] [CommRing B]
    [Algebra A U] [Algebra A R] [Algebra A B] [Algebra A S] [Algebra U S] [Algebra R S]
    [IsScalarTower A U S] [IsScalarTower A R S]

attribute [local instance] Algebra.TensorProduct.rightAlgebra
local notation "H" => S ⊗[R] (R ⊗[A] B)
local notation "D" => U ⊗[A] B

theorem tensor_inj (M : Submonoid A) [IsLocalization M U]
    (hi : Injective (algebraMap A B)) :
    Injective (algebraMap U (D)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨⟨r,s⟩,hr⟩ := IsLocalization.surj M x
  change x * algebraMap A U s.val = algebraMap A U r at hr
  have he : algebraMap B (D) (algebraMap A B r) = algebraMap B (D) 0 := by
    rw [← IsScalarTower.algebraMap_apply A B (D),IsScalarTower.algebraMap_apply A U (D),← hr,
      map_mul,hx,zero_mul,map_zero]
  obtain ⟨⟨a,ha⟩,hu⟩ := (IsLocalization.eq_iff_exists
    (Algebra.algebraMapSubmonoid B M) (D)).mp he
  obtain ⟨d,hd,rfl⟩ := ha
  have hz : algebraMap A U r = algebraMap A U 0 :=
    (IsLocalization.eq_iff_exists M U).mpr ⟨⟨d,hd⟩,hi (by
      change algebraMap A B (d * r) = algebraMap A B (d * 0)
      rw [map_mul,map_mul,map_zero]
      exact hu)⟩
  apply (IsLocalization.map_units U s).mul_left_inj.mp
  rw [zero_mul, hr,hz,map_zero]

theorem restrict_dedekind {E G : Type} [CommRing E] [CommRing G]
    [Algebra U E] [Algebra E G] [IsDedekindDomain E] (M : Submonoid U)
    [IsLocalization (Algebra.algebraMapSubmonoid E M) G]
    (hM : 0 ∉ M) (hi : Injective (algebraMap U E)) : IsDedekindDomain G := by
  have hm : Algebra.algebraMapSubmonoid E M ≤ E⁰ := by
    rintro _ ⟨x,hx,rfl⟩
    rw [mem_nonZeroDivisors_iff_ne_zero]
    exact fun e => hM ((hi (e.trans (map_zero _).symm)) ▸ hx)
  let _ := IsLocalization.isDomain_of_le_nonZeroDivisors G hm
  exact IsLocalization.isDedekindDomain E hm G

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
