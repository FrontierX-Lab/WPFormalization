import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeFlatPrincipalEquation

/-! A regular affine marking on the actual closed fibre lifts to a regular marking locally. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

open TensorProduct

namespace WP.AlgebraicGeometry

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] [IsNoetherianRing A] [IsLocalRing A]
  [Module.Flat R A] (ε : A →ₐ[R] R) (m : Ideal R)

private abbrev I := RingHom.ker ε.toRingHom
private abbrev M := m.map (algebraMap R A)
private abbrev κ := R ⧸ m

private def markingIdealRetraction : A →ₗ[R] (I ε).restrictScalars R :=
  (LinearMap.id - (Algebra.linearMap R A).comp ε.toLinearMap).codRestrict _ fun x => by
    change ε (x - algebraMap R A (ε x)) = 0
    rw [map_sub, AlgHom.commutes]
    exact sub_self _

omit [IsNoetherianRing A] [IsLocalRing A] in
private theorem markingIdealFlat : Module.Flat R ((I ε).restrictScalars R) := by
  let J := (I ε).restrictScalars R
  apply Module.Flat.of_retract J.subtype (markingIdealRetraction ε)
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  have hx : ε x.val = 0 := x.property
  simp [markingIdealRetraction, J, hx]

/-- A lift of the actual fibre marking generator is regular on the original
local flat affine curve if its image is regular in the actual fibre ring. -/
theorem relativeFlatMark_regularPrincipalOfFibre
    (hm : M (A := A) m ≤ IsLocalRing.maximalIdeal A) (g : A) (hg : g ∈ I ε)
    (hFibre : (I ε).map (Ideal.Quotient.mk (M (A := A) m)) =
      Ideal.span {Ideal.Quotient.mk (M (A := A) m) g})
    (hRegular : Ideal.Quotient.mk (M (A := A) m) g ∈ nonZeroDivisorsRight (A ⧸ M (A := A) m)) :
    I ε = Ideal.span {g} ∧ g ∈ nonZeroDivisorsRight A := by
  have hSurj : Function.Surjective ε := fun x => ⟨algebraMap R A x, ε.commutes x⟩
  have hI : I ε = Ideal.span {g} := relativeNodeDefiningIdeal_span_of_fibre ε hSurj m hm g hg hFibre
  refine ⟨hI, ?_⟩
  let α : A →ₗ[A] I ε := (LinearMap.toSpanSingleton A A g).codRestrict _ fun x => (I ε).mul_mem_left x hg
  let K : Ideal A := α.ker
  let J := K.restrictScalars R
  let a := α.restrictScalars R
  let : Module.Flat R ((I ε).restrictScalars R) := markingIdealFlat ε
  let : Module.Flat R (I ε) := Module.Flat.of_linearEquiv
    (((I ε : Submodule A A).restrictScalarsEquiv R).restrictScalars R).symm
  have ha : Function.Surjective a := by
    rintro ⟨x, hx⟩
    rw [hI, Ideal.mem_span_singleton] at hx
    obtain ⟨r, hr⟩ := hx
    refine ⟨r, Subtype.ext ?_⟩
    change r * g = x
    rw [hr, mul_comm]
  have hEx : Function.Exact J.subtype a := LinearMap.exact_subtype_ker_map a
  have hj := LinearMap.lTensor_injective_of_exact_of_flat a ha J.subtype J.injective_subtype hEx (κ m)
  have hKM : K ≤ M (A := A) m * K := by
    intro x hx
    let xx : J := ⟨x, hx⟩
    have hmul : x * g = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
    let π := Ideal.Quotient.mk (M (A := A) m)
    have hx₀ : π x = 0 := by
      have hReg : ∀ y, y * (Ideal.Quotient.mk (M (A := A) m) g) = 0 → y = 0 := hRegular
      apply hReg (π x)
      change π x * π g = 0
      rw [← map_mul, hmul, map_zero]
    have hxM : x ∈ M (A := A) m := Ideal.Quotient.eq_zero_iff_mem.mp hx₀
    have hz : (J.subtype.lTensor (κ m)) (1 ⊗ₜ[R] xx) = 0 := by
      rw [LinearMap.lTensor_tmul]
      change (1 : κ m) ⊗ₜ[R] x = 0
      have hr : x ∈ LinearMap.ker (TensorProduct.mk R (κ m) A 1) := by
        rw [LinearMap.ker_tensorProductMk, Ideal.smul_top_eq_map]
        exact hxM
      exact hr
    have hxx : xx ∈ m • (⊤ : Submodule R J) := by
      rw [← LinearMap.ker_tensorProductMk]
      apply hj
      rw [map_zero]
      exact hz
    have hx' : x ∈ (m • (⊤ : Submodule R J)).map J.subtype :=
      Submodule.mem_map.mpr ⟨xx, hxx, rfl⟩
    rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype,
      ← Ideal.smul_restrictScalars, Ideal.smul_eq_mul] at hx'
    exact hx'
  have hJac : M (A := A) m ≤ (⊥ : Ideal A).jacobson := by
    rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
    exact hm
  have hK : K = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ _
    (IsNoetherian.noetherian K) hKM hJac
  rw [mem_nonZeroDivisorsRight_iff]
  intro x hx
  have hx' : x ∈ K := LinearMap.mem_ker.mpr (Subtype.ext hx)
  rw [hK] at hx'
  exact hx'

end WP.AlgebraicGeometry
