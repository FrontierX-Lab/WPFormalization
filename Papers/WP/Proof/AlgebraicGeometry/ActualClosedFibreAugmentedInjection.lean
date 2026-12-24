import Papers.WP.Proof.AlgebraicGeometry.ActualClosedFibreFiniteCoefficients

/-! Extending the linear independence of added principal parts to the prime fibres. -/

noncomputable section
set_option autoImplicit false

open TensorProduct

namespace WP.AlgebraicGeometry

variable {R M N V : Type} [CommRing R] [AddCommGroup M] [AddCommGroup N] [AddCommGroup V]
  [Module R M] [Module R N] [Module R V]

/-- If a finite family of supplementary directions is independent modulo the image of `d`
on the closed fibre, the same holds on any prime fibre where `d` is injective. -/
theorem actualClosedFibreInjective_coprod_on_prime
    [IsLocalRing R] [IsNoetherianRing R] [Module.Finite R V]
    [Module.Flat R (M × V)] [Module.Flat R N]
    (d : M →ₗ[R] N) (c : V →ₗ[R] N) (m : Ideal R) [m.IsMaximal]
    (h : Function.Injective ((d.coprod c).lTensor (R ⧸ m)))
    (q : Ideal R) [q.IsPrime] (hd : Function.Injective (d.lTensor q.ResidueField)) :
    Function.Injective ((d.coprod c).lTensor q.ResidueField) := by
  let i := LinearMap.inl R M V
  let p := LinearMap.snd R M V
  have hpi : Function.Exact i p := by
    rintro ⟨x, y⟩
    constructor
    · intro hy
      exact ⟨x, Prod.ext rfl hy.symm⟩
    · rintro ⟨a, ha⟩
      exact (congrArg Prod.snd ha).symm
  have hp : Function.Surjective p := fun v => ⟨(0, v), rfl⟩
  have hcomp : (d.coprod c).comp i = d := by
    apply LinearMap.ext
    intro x
    change d x + c 0 = d x
    rw [map_zero, add_zero]
  apply actualClosedFibreInjective_residue_of_finiteCoefficients (d.coprod c) p m h q
  intro z hz hzero
  obtain ⟨x, hx⟩ := (lTensor_exact q.ResidueField hpi hp z).mp hzero
  rw [← hx] at hz ⊢
  have hdx : d.lTensor q.ResidueField x = 0 := by
    rw [← hcomp, LinearMap.lTensor_comp]
    exact hz
  rw [hd (hdx.trans (map_zero _).symm), map_zero]

end WP.AlgebraicGeometry
