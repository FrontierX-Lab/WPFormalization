import Papers.WP.Proof.AlgebraicGeometry.ActualAffineRelativeFibreBijection

/-! Truncation of an actual flat Čech complex at an exact positive
degree, for the residue-field lifting of degree-zero sections. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry

variable {R X Y : Type} [CommRing R]
  [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]

/-- A flat module surjecting onto a flat module has flat kernel. -/
theorem actualLinearMap_ker_flat_of_surjective [Module.Flat R X] [Module.Flat R Y]
    (d : X →ₗ[R] Y) (hd : Function.Surjective d) : Module.Flat R (LinearMap.ker d) := by
  let i := (LinearMap.ker d).subtype
  apply Module.Flat.iff_rTensor_preserves_injective_linearMap.mpr
  intro A B _ _ _ _ f hf
  have hi : Function.Injective (i.lTensor A) :=
    d.lTensor_injective_of_exact_of_flat hd i (LinearMap.ker d).subtype_injective
      d.exact_subtype_ker_map A
  have ht : Function.Injective (f.rTensor X) :=
    Module.Flat.rTensor_preserves_injective_linearMap f hf
  intro x y hxy
  apply hi
  apply ht
  have h : (f.rTensor X).comp (i.lTensor A) =
      (i.lTensor B).comp (f.rTensor (LinearMap.ker d)) := by simp
  exact (congrArg (fun l : A ⊗[R] LinearMap.ker d →ₗ[R] B ⊗[R] X => l x) h).trans
    ((congrArg (i.lTensor B) hxy).trans
      (congrArg (fun l : A ⊗[R] LinearMap.ker d →ₗ[R] B ⊗[R] X => l y) h).symm)

/-- A finite original cokernel vanishes when the residue-field map is
surjective. -/
theorem actualLinearMap_surjective_of_residueSurjective [IsLocalRing R]
    (d : X →ₗ[R] Y) [Module.Finite R (Y ⧸ LinearMap.range d)]
    (h : Function.Surjective (d.lTensor (IsLocalRing.ResidueField R))) : Function.Surjective d := by
  let k := IsLocalRing.ResidueField R
  have hq := (LinearMap.range d).mkQ_surjective
  have hExact := lTensor_exact k d.exact_map_mkQ_range hq
  have hZero : Subsingleton (k ⊗[R] (Y ⧸ LinearMap.range d)) := by
    refine (subsingleton_iff_forall_eq 0).mpr fun z => ?_
    obtain ⟨y,rfl⟩ := LinearMap.lTensor_surjective k hq z
    obtain ⟨x,rfl⟩ := h y
    exact hExact.apply_apply_eq_zero x
  have hQ : Subsingleton (Y ⧸ LinearMap.range d) :=
    IsLocalRing.subsingleton_tensorProduct.mp hZero
  apply LinearMap.range_eq_top.mp
  by_contra hTop
  exact (not_nontrivial_iff_subsingleton.mpr hQ)
    (Submodule.Quotient.nontrivial_iff.mpr (by simpa [ne_comm] using hTop))

variable {Z : Type} [AddCommGroup Z] [Module R Z]

/-- Regard the first original differential as a map to the genuine kernel
of the second differential. -/
def actualCechTruncatedDifferential (d₀ : Z →ₗ[R] X) (d₁ : X →ₗ[R] Y)
    (h : ∀ z, d₁ (d₀ z) = 0) : Z →ₗ[R] LinearMap.ker d₁ :=
  d₀.codRestrict _ h

/-- One positive degree can be removed from the original flat complex.
This uses its true two positive cohomology modules and lifts original
residue cycles in degree zero. -/
theorem exists_actualThreeTermCechCycleLift [IsLocalRing R]
    [Module.Flat R X] [Module.Flat R Y] (d₀ : Z →ₗ[R] X) (d₁ : X →ₗ[R] Y)
    (h : ∀ z, d₁ (d₀ z) = 0)
    [Module.Finite R (Y ⧸ LinearMap.range d₁)]
    [Module.Finite R ((LinearMap.ker d₁) ⧸
      LinearMap.range (actualCechTruncatedDifferential d₀ d₁ h))]
    (h₁ : Function.Exact (d₀.lTensor (IsLocalRing.ResidueField R))
      (d₁.lTensor (IsLocalRing.ResidueField R)))
    (h₂ : Function.Surjective (d₁.lTensor (IsLocalRing.ResidueField R)))
    (z : LinearMap.ker (d₀.lTensor (IsLocalRing.ResidueField R))) :
    ∃ x : LinearMap.ker d₀, (1 : IsLocalRing.ResidueField R) ⊗ₜ[R] x.val = z.val := by
  let k := IsLocalRing.ResidueField R
  let d := actualCechTruncatedDifferential d₀ d₁ h
  let i := (LinearMap.ker d₁).subtype
  have hd₁ := actualLinearMap_surjective_of_residueSurjective d₁ h₂
  let : Module.Flat R (LinearMap.ker d₁) := actualLinearMap_ker_flat_of_surjective d₁ hd₁
  have hi : Function.Injective (i.lTensor k) :=
    d₁.lTensor_injective_of_exact_of_flat hd₁ i (LinearMap.ker d₁).subtype_injective
      d₁.exact_subtype_ker_map k
  have he := lTensor_exact k d₁.exact_subtype_ker_map hd₁
  have hc (w : k ⊗[R] Z) : i.lTensor k (d.lTensor k w) = d₀.lTensor k w := by
    change ((i.lTensor k).comp (d.lTensor k)) w = _
    rw [← LinearMap.lTensor_comp]
    rfl
  have hd : Function.Surjective (d.lTensor k) := by
    intro w
    obtain ⟨v,hv⟩ := (h₁ _).mp (he.apply_apply_eq_zero w)
    exact ⟨v,hi ((hc v).trans hv)⟩
  let z' : LinearMap.ker (d.lTensor k) := ⟨z.val,hi (by rw [hc, map_zero]; exact z.property)⟩
  obtain ⟨x,hx⟩ := liftRelativeCechCycle_of_residueSurjective d hd z'
  exact ⟨⟨x.val,congrArg Subtype.val x.property⟩,hx⟩

end WP.AlgebraicGeometry
