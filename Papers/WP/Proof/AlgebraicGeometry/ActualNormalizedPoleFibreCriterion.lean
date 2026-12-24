import Papers.WP.Proof.AlgebraicGeometry.ActualClosedFibreAugmentedInjection
import Papers.WP.Proof.AlgebraicGeometry.ActualCochainClassAugmentationScalar
import Papers.WP.Proof.AlgebraicGeometry.ActualFinitePoleCochainAugmentation
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedPoleComplexScalar

/-! Propagation of a closed-fibre basis of principal parts to a relative correction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory TensorProduct

namespace WP.AlgebraicGeometry

variable {R : Type} [CommRing R] (C : CochainComplex (ModuleCat.{0} R) ℕ)
  {V : Type} [AddCommGroup V] [Module R V]

private abbrev d (n : ℕ) := (C.d n (n + 1)).hom

variable (K : Type) [Field K] [Algebra R K]
  (i : R →ₗ[R] C.X 0) (e : C.X 0 →ₗ[R] R)
  (c : V →ₗ[R] C.X 1) (hc : ∀ v, d C 1 (c v) = 0)

private abbrev δ (n : ℕ) := (d C n).baseChange K

/-- Constants in the ground-changed cochain space. -/
def actualPoleScalarConstants : K →ₗ[K] K ⊗[R] C.X 0 :=
  (i.baseChange K).comp (AlgebraTensorModule.rid R K K).symm.toLinearMap

private theorem eval_constant (he : ∀ a, e (i a) = a) (k : K) :
    actualCochainScalarEvaluation K e (actualPoleScalarConstants C K i k) = k := by
  change e (i 1) • k = k
  rw [he, one_smul]

private theorem boundary_cycle (x : K ⊗[R] C.X 0) :
    δ C K 0 x ∈ LinearMap.ker (δ C K 1) := by
  change δ C K 1 (δ C K 0 x) = 0
  induction x using TensorProduct.inductionOn with
  | tmul k x =>
    have h : d C 1 (d C 0 x) = 0 := ConcreteCategory.congr_hom (C.d_comp_d 0 1 2) x
    change k ⊗ₜ[R] d C 1 (d C 0 x) = 0
    rw [h, tmul_zero]
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]

include hc in
private theorem pole_cycle (v : K ⊗[R] V) :
    c.baseChange K v ∈ LinearMap.ker (δ C K 1) := by
  change δ C K 1 (c.baseChange K v) = 0
  induction v using TensorProduct.inductionOn with
  | tmul k v =>
    change k ⊗ₜ[R] d C 1 (c v) = 0
    rw [hc, tmul_zero]
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]

private abbrev boundaries :=
  LinearMap.range ((δ C K 0).codRestrict (LinearMap.ker (δ C K 1)) (boundary_cycle C K))

/-- The actual quotient of first cycles by degree-zero boundaries after base change. -/
abbrev ActualPoleScalarH1 := LinearMap.ker (δ C K 1) ⧸ boundaries C K

/-- Restrict the chosen principal parts to the fibre and take their cohomology classes. -/
def actualPoleScalarClassMap : K ⊗[R] V →ₗ[K] ActualPoleScalarH1 C K :=
  (boundaries C K).mkQ.comp
    ((c.baseChange K).codRestrict (LinearMap.ker (δ C K 1)) (pole_cycle C K c hc))

/-- Independence can be checked by testing whether an actual linear combination
of the pulled-back cocycles is an ordinary degree-zero coboundary. -/
theorem actualPoleScalarClassMap_injective_iff :
    Function.Injective (actualPoleScalarClassMap C K c hc) ↔
      ∀ v, c.baseChange K v ∈ LinearMap.range (δ C K 0) → v = 0 := by
  rw [injective_iff_map_eq_zero]
  refine forall_congr' fun v => ?_
  change ((boundaries C K).mkQ
    ⟨c.baseChange K v, pole_cycle C K c hc v⟩ = 0 → v = 0) ↔ _
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro h ⟨x, hx⟩
    exact h ⟨x, Subtype.ext hx⟩
  · rintro h ⟨x, hx⟩
    exact h ⟨x, congrArg Subtype.val hx⟩

private abbrev normalized :=
  (((δ C K 0).prod (actualCochainScalarEvaluation K e)).coprod
    ((c.baseChange K).prod (0 : K ⊗[R] V →ₗ[K] K)))

theorem actualNormalizedPoleComplex_scalarExact_of_finrank
    [FiniteDimensional K (K ⊗[R] V)] [FiniteDimensional K (ActualPoleScalarH1 C K)]
    (he : ∀ a, e (i a) = a)
    (hi : Function.Exact (actualPoleScalarConstants C K i) (δ C K 0))
    (hdim : Module.finrank K (K ⊗[R] V) = Module.finrank K (ActualPoleScalarH1 C K))
    (hhigher : ∀ n, Function.Exact ((d C (n + 1)).lTensor K) ((d C (n + 2)).lTensor K))
    (hinj : Function.Injective (normalized C K e c)) :
    actualCochainScalarExact (actualNormalizedPoleComplex C e c hc) K := by
  have hconst := eval_constant C K i e he
  have hspan := (actualFinitePoleCochainAugmentation_exact
    (actualPoleScalarConstants C K i) (δ C K 0) (δ C K 1) (c.baseChange K)
    (actualCochainScalarEvaluation K e) (boundary_cycle C K) (pole_cycle C K c hc)
    hdim hi hconst hinj).2.2
  apply actualNormalizedPoleComplex_scalarExact C e c hc K hinj _ hspan hhigher
  intro a
  exact ⟨actualPoleScalarConstants C K i a, (hi _).mpr ⟨a, rfl⟩, hconst a⟩

/-- An independent system on the closed fibre detects the normalized differential there. -/
theorem actualNormalizedPoleTensor_injective_of_independent
    (he : ∀ a, e (i a) = a)
    (hi : Function.Exact (actualPoleScalarConstants C K i) (δ C K 0))
    (hind : Function.Injective (actualPoleScalarClassMap C K c hc)) :
    Function.Injective ((((d C 0).prod e).coprod (c.prod (0 : V →ₗ[R] R))).lTensor K) := by
  apply (actualNormalizedPoleTensor_injective_iff K (d C 0) c e).mpr
  exact actualNormalizedPoleCochain_injective_of_independent (actualPoleScalarConstants C K i)
    (δ C K 0) (δ C K 1) (c.baseChange K) (actualCochainScalarEvaluation K e)
    (boundary_cycle C K) (pole_cycle C K c hc) hi (eval_constant C K i e he) hind

section Tower

variable (S T : Type) [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
  [Algebra S T] [IsScalarTower R S T] [Module.FaithfullyFlat S T]

/-- The same injection may be checked after passing from a residue field
to any of its field extensions. -/
theorem actualPoleTensor_injective_iff_tower
    {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N] (f : M →ₗ[R] N) :
    Function.Injective (f.lTensor S) ↔ Function.Injective (f.lTensor T) := by
  let a := AlgebraTensorModule.cancelBaseChange R S T T M
  let b := AlgebraTensorModule.cancelBaseChange R S T T N
  have comm (x : T ⊗[S] (S ⊗[R] M)) :
      b ((f.baseChange S).lTensor T x) = f.baseChange T (a x) := by
    change b (((f.baseChange S).baseChange T) x) = f.baseChange T (a x)
    rw [LinearMap.baseChange_baseChange]
    exact b.apply_symm_apply _
  change Function.Injective (f.baseChange S) ↔ Function.Injective (f.baseChange T)
  rw [← Module.FaithfullyFlat.lTensor_injective_iff_injective S T (f.baseChange S)]
  constructor
  · intro hinj x y hxy
    apply a.symm.injective
    apply hinj
    apply b.injective
    rw [comm, comm, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hxy]
  · intro hinj x y hxy
    apply a.injective
    apply hinj
    exact (comm x).symm.trans ((congrArg b hxy).trans (comm y))

end Tower

variable [IsLocalRing R] [IsNoetherianRing R] [Module.Finite R V] [Module.Flat R V]

set_option maxHeartbeats 1500000 in
-- The two scalar towers act on the same cochain terms and on their products.
/-- Compute exactness at an arbitrary prime from the independent closed-fibre directions,
using only the constants and cohomology dimensions on a geometric fibre above the prime. -/
theorem actualNormalizedPoleComplex_residueExact_of_geometric
    (hFlat : ∀ n, Module.Flat R (C.X n)) (he : ∀ a, e (i a) = a)
    (hclosed : Function.Injective ((((d C 0).prod e).coprod (c.prod (0 : V →ₗ[R] R))).lTensor
      (IsLocalRing.ResidueField R)))
    (q : Ideal R) [q.IsPrime] [Algebra q.ResidueField K] [IsScalarTower R q.ResidueField K]
    [FiniteDimensional K (K ⊗[R] V)] [FiniteDimensional K (ActualPoleScalarH1 C K)]
    (hi : Function.Exact (actualPoleScalarConstants C K i) (δ C K 0))
    (hdim : Module.finrank K (K ⊗[R] V) = Module.finrank K (ActualPoleScalarH1 C K))
    (hhigher : ∀ n, Function.Exact ((d C (n + 1)).lTensor K) ((d C (n + 2)).lTensor K)) :
    actualCochainScalarExact (actualNormalizedPoleComplex C e c hc) q.ResidueField := by
  let : Module.Flat R (C.X 0) := hFlat 0
  let : Module.Flat R (C.X 1) := hFlat 1
  let : Module.Flat R (C.X 0 × V) := actualFlatCochainPair (R := R) (C.X 0) V
  let : Module.Flat R (C.X 1 × R) := actualFlatCochainPair (R := R) (C.X 1) R
  let f := (d C 0).prod e
  let g := c.prod (0 : V →ₗ[R] R)
  have hregular := actualNormalizedRegularCochain_injective (actualPoleScalarConstants C K i)
    (δ C K 0) (actualCochainScalarEvaluation K e) hi (eval_constant C K i e he)
  have hregular' := (actualPoleTensor_injective_iff_tower q.ResidueField K f).mpr
    ((actualCochainScalarEvaluation_injective_iff K (d C 0) e).mpr hregular)
  have hqinj := actualClosedFibreInjective_coprod_on_prime f g (IsLocalRing.maximalIdeal R)
    hclosed q hregular'
  have hinj := (actualPoleTensor_injective_iff_tower q.ResidueField K (f.coprod g)).mp hqinj
  apply actualCochainScalarExact_descend_tower (S := q.ResidueField) (T := K)
  exact actualNormalizedPoleComplex_scalarExact_of_finrank C K i e c hc he hi hdim hhigher
    ((actualNormalizedPoleTensor_injective_iff K (d C 0) c e).mp hinj)

end WP.AlgebraicGeometry
