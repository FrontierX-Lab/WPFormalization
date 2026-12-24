import Papers.WP.Proof.AlgebraicGeometry.ActualNilpotentAffineFibreIso
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! Lifting arbitrary bases of flat modules from a nilpotent quotient.
The basis need not be finite. -/

noncomputable section
set_option autoImplicit false

open TensorProduct Module
open scoped TensorProduct

namespace WP.AlgebraicGeometry.NilpotentBasis

private theorem surjective
    {R X Y : Type} [CommRing R] (I : Ideal R) [AddCommGroup X] [AddCommGroup Y]
    [Module R X] [Module R Y] (d : X →ₗ[R] Y)
    (hNil : IsNilpotent I)
    (h : Function.Surjective (d.lTensor (R ⧸ I))) :
    Function.Surjective d := by
  let Q := Y ⧸ LinearMap.range d
  let m := I
  let k := R ⧸ I
  have hQ₀ : Subsingleton (k ⊗[R] Q) := by
    have hq := (LinearMap.range d).mkQ_surjective
    have hExact := lTensor_exact k d.exact_map_mkQ_range hq
    refine (subsingleton_iff_forall_eq 0).mpr fun z => ?_
    obtain ⟨y,hy⟩ := LinearMap.lTensor_surjective k hq z
    obtain ⟨x,rfl⟩ := h y
    exact hy.symm.trans (hExact.apply_apply_eq_zero x)
  let e := TensorProduct.quotTensorEquivQuotSMul Q m
  have hm : (m • ⊤ : Submodule R Q) = ⊤ := by
    apply top_unique
    intro q _
    apply (Submodule.Quotient.mk_eq_zero (p := (m • ⊤ : Submodule R Q)) (x := q)).mp
    exact e.symm.injective (hQ₀.elim _ _)
  have hp (n : ℕ) : (m ^ n • ⊤ : Submodule R Q) = ⊤ := by
    induction n with
    | zero => rw [pow_zero, one_smul]
    | succ n ih => rw [pow_succ', Submodule.mul_smul, ih, hm]
  obtain ⟨n,hn⟩ := hNil
  have hn' : m ^ n = 0 := hn
  have hb := hp n
  rw [hn', zero_smul, Submodule.zero_eq_bot] at hb
  have hQ : Subsingleton Q := by
    constructor
    intro x y
    have z (q : Q) : q = 0 := by
      have hq : q ∈ (⊤ : Submodule R Q) := Submodule.mem_top
      rw [← hb] at hq
      exact (Submodule.mem_bot (R := R) (M := Q)).mp hq
    exact (z x).trans (z y).symm
  apply LinearMap.range_eq_top.mp
  by_contra hTop
  exact (not_nontrivial_iff_subsingleton.mpr hQ)
    (Submodule.Quotient.nontrivial_iff.mpr (by simpa [ne_comm] using hTop))

private theorem subsingleton {R M : Type} [CommRing R] (I : Ideal R) [AddCommGroup M]
    [Module R M] (hNil : IsNilpotent I) (h : Subsingleton ((R ⧸ I) ⊗[R] M)) : Subsingleton M := by
  let d : R →ₗ[R] M := 0
  have hSurj : Function.Surjective (d.lTensor (R ⧸ I)) := fun q => ⟨0, h.elim _ _⟩
  have hd := surjective I d hNil hSurj
  refine (subsingleton_iff_forall_eq 0).mpr fun m => ?_
  obtain ⟨x, hx⟩ := hd m
  exact hx.symm

theorem bijective
    {R A B : Type} [CommRing R] (I : Ideal R) [AddCommGroup A] [AddCommGroup B]
    [Module R A] [Module R B] [Module.Flat R B] (d : A →ₗ[R] B)
    (hNil : IsNilpotent I)
    (h : Function.Bijective (d.lTensor (R ⧸ I))) :
    Function.Bijective d := by
  let k := R ⧸ I
  let N := LinearMap.ker d
  let i := N.subtype
  have hd := surjective I d hNil h.surjective
  have hi : Function.Injective (i.lTensor k) :=
    d.lTensor_injective_of_exact_of_flat hd i N.subtype_injective d.exact_subtype_ker_map k
  have hN : Subsingleton (k ⊗[R] N) := by
    refine (subsingleton_iff_forall_eq 0).mpr fun z => hi (h.injective ?_)
    rw [map_zero, map_zero]
    change ((d.lTensor k).comp (i.lTensor k)) z = 0
    rw [← LinearMap.lTensor_comp, LinearMap.comp_ker_subtype, LinearMap.lTensor_zero]
    rfl
  let hN₀ := subsingleton I hNil hN
  have hKer : LinearMap.ker d = ⊥ := by
    apply bot_unique
    intro x hx
    exact (Submodule.mem_bot (R := R) (M := A)).mpr
      (congrArg (fun z : N => z.val) (hN₀.elim ⟨x,hx⟩ 0))
  exact ⟨LinearMap.ker_eq_bot.mp hKer,hd⟩

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] [Module.Flat R M]
    (I : Ideal R) (hNil : IsNilpotent I)

include hNil in
/-- Any chosen lifts of the reduced basis vectors constitute a basis of the flat module. -/
theorem lift {ι : Type} (v : ι → M) (b : Basis ι (R ⧸ I) ((R ⧸ I) ⊗[R] M))
    (h : ∀ i, 1 ⊗ₜ[R] v i = b i) : ∃ a : Basis ι R M, ∀ i, a i = v i := by
  let e : Basis ι R (ι →₀ R) := Finsupp.basisSingleOne
  let d := e.constr R v
  let k := R ⧸ I
  let f := (e.baseChange k).equiv b (Equiv.refl _)
  have he : LinearMap.baseChange k d = f.toLinearMap := by
    apply (e.baseChange k).ext
    intro i
    change (LinearMap.baseChange k d) _ =
      ((e.baseChange k).equiv b (Equiv.refl _)) ((e.baseChange k) i)
    rw [Basis.equiv_apply, Basis.baseChange_apply, LinearMap.baseChange_tmul,
      show d (e i) = v i from e.constr_basis R v i, h i]
    rfl
  have hd : Function.Bijective (LinearMap.baseChange k d) := he ▸ f.bijective
  let E := LinearEquiv.ofBijective d (bijective I d hNil hd)
  exact ⟨e.map E, fun i => (e.map_apply E i).trans (e.constr_basis R v i)⟩

end WP.AlgebraicGeometry.NilpotentBasis
