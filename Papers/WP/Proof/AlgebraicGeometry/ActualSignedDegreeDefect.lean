import Papers.WP.Proof.AlgebraicGeometry.ActualSignedDegreeDomain
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineModuleCechNativeH1

/-! Comparison of cohomological dimensions from local codimensions on charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.SignedDegree

open Module LinearMap

variable {K V X Y W Z : Type} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]

/-- A linear map with a given finite defect in its target. -/
structure Defect (f : V →ₗ[K] X) (n : ℕ) : Prop where
  inj : Function.Injective f
  finite : FiniteDimensional K (X ⧸ range f)
  rank : finrank K (X ⧸ range f) = n

/-- The defects over a finite family add. -/
theorem Defect.pi {ι : Type} [Fintype ι] {A B : ι → Type}
    [∀ i, AddCommGroup (A i)] [∀ i, Module K (A i)]
    [∀ i, AddCommGroup (B i)] [∀ i, Module K (B i)]
    {f : ∀ i, A i →ₗ[K] B i} {n : ι → ℕ} (h : ∀ i, Defect (f i) (n i)) :
    Defect (piMap f) (∑ i, n i) := by
  let q := piMap fun i => (range (f i)).mkQ
  have hs : Function.Surjective q := by
    intro y
    choose x hx using fun i => (range (f i)).mkQ_surjective (y i)
    exact ⟨x, funext hx⟩
  have hk : range (piMap f) = ker q := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact funext fun i => (Submodule.Quotient.mk_eq_zero _).mpr ⟨x i, rfl⟩
    · intro hy
      choose x hx using fun i => (Submodule.Quotient.mk_eq_zero (range (f i))).mp
        (show (range (f i)).mkQ (y i) = 0 from congrFun (show q y = 0 from hy) i)
      exact ⟨x, funext hx⟩
  let E := (Submodule.quotEquivOfEq _ _ hk).trans (q.quotKerEquivOfSurjective hs)
  let (i : ι) := (h i).finite
  refine ⟨fun x y e => funext fun i => (h i).inj (congrFun e i),
    Module.Finite.of_injective E.toLinearMap E.injective, ?_⟩
  rw [E.finrank_eq, Module.finrank_pi_fintype]
  exact Finset.sum_congr rfl fun i _ => (h i).rank

/-- Two differentials agree after restriction to a common source.
Taking the difference cancels the cohomology of that source. -/
theorem compare (d : X →ₗ[K] W) (e : Y →ₗ[K] Z) (u : W ≃ₗ[K] Z)
    (f : V →ₗ[K] X) (g : V →ₗ[K] Y) {a b : ℕ}
    (hf : Defect f a) (hg : Defect g b) (h : ∀ x, u (d (f x)) = e (g x))
    [FiniteDimensional K (ker d)] [FiniteDimensional K (W ⧸ range d)]
    [FiniteDimensional K (ker e)] [FiniteDimensional K (Z ⧸ range e)] :
    (b : ℤ) - a = (finrank K (ker e) : ℤ) - finrank K (Z ⧸ range e) -
      ((finrank K (ker d) : ℤ) - finrank K (W ⧸ range d)) := by
  let _ := hf.finite
  let _ := hg.finite
  have hK : ker (d.comp f) = ker (e.comp g) := by
    ext x
    change d (f x) = 0 ↔ e (g x) = 0
    rw [← h, map_eq_zero_iff _ u.injective]
  have hR : (range (d.comp f)).map u.toLinearMap = range (e.comp g) := by
    rw [← range_comp, show u.toLinearMap.comp (d.comp f) = e.comp g from LinearMap.ext h]
  have h₁ := change_domain d f hf.inj
  have h₂ := change_domain e g hg.inj
  rw [hK, (Submodule.Quotient.equiv _ _ u hR).finrank_eq, hf.rank] at h₁
  rw [hg.rank] at h₂
  omega

end WP.AlgebraicGeometry.MarkedCurves.SignedDegree
