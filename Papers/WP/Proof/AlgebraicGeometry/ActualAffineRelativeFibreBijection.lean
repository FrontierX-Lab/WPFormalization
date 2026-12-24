import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Spectrum.Prime.RingHom

/-! Relative residue-field detection for finite modules on actual
affine charts of a relative morphism. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open TensorProduct

namespace WP.AlgebraicGeometry

private theorem tensorCokernel_subsingleton_of_surjective {R X Y Q K : Type} [CommRing R]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    [AddCommGroup Q] [Module R Q] [AddCommGroup K] [Module R K]
    (f : X →ₗ[R] Y) (g : Y →ₗ[R] Q)
    (hg : Function.Surjective g) (he : Function.Exact f g)
    (hf : Function.Surjective (f.lTensor K)) : Subsingleton (K ⊗[R] Q) := by
  have h := lTensor_exact K he hg
  refine (subsingleton_iff_forall_eq 0).mpr fun z => ?_
  obtain ⟨y, rfl⟩ := LinearMap.lTensor_surjective K hg z
  obtain ⟨x, rfl⟩ := hf y
  exact h.apply_apply_eq_zero x

variable {R A M N : Type} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]

/-- Vanishing after scalar extension to the original base residue field
excludes the actual affine point from the support of a finite module. -/
theorem affineModule_notMem_support_of_relativeFibre [Module.Finite A M]
    (q : PrimeSpectrum A)
    (h : Subsingleton ((q.comap (algebraMap R A)).asIdeal.ResidueField ⊗[R] M)) :
    q ∉ Module.support A M := by
  intro hq
  let p := q.comap (algebraMap R A)
  let k := p.asIdeal.ResidueField
  let l := q.asIdeal.ResidueField
  let φ : k →+* l := Ideal.ResidueField.map p.asIdeal q.asIdeal (algebraMap R A) rfl
  have hφ (r : R) : φ (algebraMap R k r) = algebraMap R l r := by
    rw [IsScalarTower.algebraMap_apply R A l r]
    exact Ideal.ResidueField.map_algebraMap p.asIdeal q.asIdeal (algebraMap R A) rfl r
  let b : k →ₗ[R] M →ₗ[R] (l ⊗[A] M) :=
    LinearMap.mk₂ R (fun x m => φ x ⊗ₜ[A] m)
      (fun x y m => by rw [map_add, add_tmul])
      (fun r x m => by
        rw [Algebra.smul_def, map_mul, hφ, ← Algebra.smul_def, ← smul_tmul'])
      (fun x m n => tmul_add (φ x) m n)
      (fun r x m => tmul_smul r (φ x) m)
  let g : k ⊗[R] M →ₗ[R] l ⊗[A] M := TensorProduct.lift b
  have hOne (m : M) : (1 : l) ⊗ₜ[A] m = 0 := by
    have hv : (1 : k) ⊗ₜ[R] m = 0 := h.elim _ _
    simpa only [g, TensorProduct.lift.tmul, b, LinearMap.mk₂_apply, map_one, map_zero]
      using congrArg g hv
  have hz : Subsingleton (l ⊗[A] M) := by
    refine (subsingleton_iff_forall_eq 0).mpr fun z => ?_
    induction z using TensorProduct.inductionOn with
    | tmul x m =>
      have hx : x ⊗ₜ[A] m = x • ((1 : l) ⊗ₜ[A] m) := by rw [smul_tmul', smul_eq_mul, mul_one]
      rw [hx, hOne, smul_zero]
    | add u v hu hv => rw [hu, hv, add_zero]
  exact (not_nontrivial_iff_subsingleton.mpr hz)
    ((Module.mem_support_iff_nontrivial_residueField_tensorProduct q).mp hq)

/-- A finite module on the actual affine chart vanishes if its base
residue-field tensors vanish at every point of the original base. -/
theorem affineModule_subsingleton_of_relativeFibres [Module.Finite A M]
    (h : ∀ p : PrimeSpectrum R, Subsingleton (p.asIdeal.ResidueField ⊗[R] M)) :
    Subsingleton M := by
  apply (Module.support_eq_empty_iff (R := A)).mp
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro q
  exact affineModule_notMem_support_of_relativeFibre (R := R) q (h _)

variable [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]

/-- Surjectivity is detected on the actual residue-field base changes
of a linear map with finite target on the affine chart. -/
theorem affineModule_surjective_of_relativeFibres [Module.Finite A N] (f : M →ₗ[A] N)
    (h : ∀ p : PrimeSpectrum R,
      Function.Surjective ((f.restrictScalars R).lTensor p.asIdeal.ResidueField)) :
    Function.Surjective f := by
  let Q := N ⧸ LinearMap.range f
  let q : N →ₗ[R] Q := (LinearMap.range f).mkQ.restrictScalars R
  have hq : Function.Surjective q := (LinearMap.range f).mkQ_surjective
  have hqf : Function.Exact (f.restrictScalars R) q := f.exact_map_mkQ_range
  have hQ : Subsingleton Q :=
    affineModule_subsingleton_of_relativeFibres (R := R) (A := A) fun p => by
      exact tensorCokernel_subsingleton_of_surjective _ _ hq hqf (h p)
  apply LinearMap.range_eq_top.mp
  by_contra hTop
  exact (not_nontrivial_iff_subsingleton.mpr hQ)
    (Submodule.Quotient.nontrivial_iff.mpr (by simpa [ne_comm] using hTop))

private theorem tensorKernel_subsingleton_of_surjective {L : Type} [AddCommGroup L] [Module R L]
    [Module.Flat R N] (f : M →ₗ[A] N) (hf : Function.Surjective f)
    (h : Function.Injective ((f.restrictScalars R).lTensor L)) :
    Subsingleton (L ⊗[R] LinearMap.ker f) := by
  let K := LinearMap.ker f
  let i : K →ₗ[R] M := K.subtype.restrictScalars R
  have hi : Function.Injective i := Subtype.val_injective
  have he : Function.Exact i (f.restrictScalars R) := f.exact_subtype_ker_map
  have hi' := LinearMap.lTensor_injective_of_exact_of_flat (f.restrictScalars R) hf i hi he L
  have he' := lTensor_exact L he hf
  refine (subsingleton_iff_forall_eq 0).mpr fun z => hi' (h ?_)
  simpa only [map_zero] using he'.apply_apply_eq_zero z

/-- A morphism between finite modules on the actual affine chart is
bijective when its original relative residue-field maps are bijective,
the target is finitely presented and flat over the original base. -/
theorem affineModule_bijective_of_relativeFibres [Module.Finite A M]
    [Module.FinitePresentation A N] [Module.Flat R N] (f : M →ₗ[A] N)
    (h : ∀ p : PrimeSpectrum R,
      Function.Bijective ((f.restrictScalars R).lTensor p.asIdeal.ResidueField)) :
    Function.Bijective f := by
  have hf : Function.Surjective f := affineModule_surjective_of_relativeFibres f fun p => (h p).2
  let K := LinearMap.ker f
  let : Module.Finite A K := Module.Finite.of_fg (Module.FinitePresentation.fg_ker f hf)
  have hK : Subsingleton K :=
    affineModule_subsingleton_of_relativeFibres (R := R) (A := A) fun p =>
      tensorKernel_subsingleton_of_surjective f hf (h p).1
  refine ⟨?_, hf⟩
  rwa [← LinearMap.ker_eq_bot, ← Submodule.subsingleton_iff_eq_bot]

/-- Surjectivity on the original single residue fibre makes the map
surjective on a principal affine neighbourhood of each point above it. -/
theorem affineModule_exists_away_surjective_of_relativeFibre [Module.Finite A N]
    (f : M →ₗ[A] N) (q : PrimeSpectrum A)
    (h : Function.Surjective
      ((f.restrictScalars R).lTensor (q.comap (algebraMap R A)).asIdeal.ResidueField)) :
    ∃ a ∉ q.asIdeal, Function.Surjective (LocalizedModule.map (Submonoid.powers a) f) := by
  let Q := N ⧸ LinearMap.range f
  let c : N →ₗ[R] Q := (LinearMap.range f).mkQ.restrictScalars R
  have hQ : q ∉ Module.support A Q := affineModule_notMem_support_of_relativeFibre (R := R) q
    (tensorCokernel_subsingleton_of_surjective _ c (LinearMap.range f).mkQ_surjective
      f.exact_map_mkQ_range h)
  let : Subsingleton (LocalizedModule q.asIdeal.primeCompl Q) :=
    Module.notMem_support_iff.mp hQ
  obtain ⟨a,ha,hqa⟩ := LocalizedModule.exists_subsingleton_away (M := Q) q.asIdeal
  exact ⟨a,ha, (f.localizedMap_surjective_iff_subsingleton_localized_coker _).mpr hqa⟩

/-- After surjectivity has been established, injectivity on the original single residue
fibre makes the map injective on a principal affine neighbourhood of the chosen point. -/
theorem affineModule_exists_away_injective_of_relativeFibre
    [Module.Finite A M] [Module.FinitePresentation A N] [Module.Flat R N]
    (f : M →ₗ[A] N) (hf : Function.Surjective f) (q : PrimeSpectrum A)
    (h : Function.Injective
      ((f.restrictScalars R).lTensor (q.comap (algebraMap R A)).asIdeal.ResidueField)) :
    ∃ a ∉ q.asIdeal, Function.Injective (LocalizedModule.map (Submonoid.powers a) f) := by
  let K := LinearMap.ker f
  let : Module.Finite A K := Module.Finite.of_fg (Module.FinitePresentation.fg_ker f hf)
  have hq : q ∉ Module.support A K := affineModule_notMem_support_of_relativeFibre (R := R) q
    (tensorKernel_subsingleton_of_surjective f hf h)
  let : Subsingleton (LocalizedModule q.asIdeal.primeCompl K) :=
    Module.notMem_support_iff.mp hq
  obtain ⟨a,ha,hka⟩ := LocalizedModule.exists_subsingleton_away (M := K) q.asIdeal
  let T := Submonoid.powers a
  let e := LinearMap.toKerIsLocalized T (LocalizedModule.mkLinearMap T M)
    (LocalizedModule.mkLinearMap T N) f
  let : IsLocalizedModule T e := LinearMap.toKerLocalized_isLocalizedModule
    (Localization T) T (LocalizedModule.mkLinearMap T M) (LocalizedModule.mkLinearMap T N) f
  let : Subsingleton (LocalizedModule T K) := hka
  have hker : Subsingleton (LinearMap.ker (LocalizedModule.map T f)) :=
    (IsLocalizedModule.iso T e).symm.subsingleton
  refine ⟨a,ha,?_⟩
  rwa [← LinearMap.ker_eq_bot, ← Submodule.subsingleton_iff_eq_bot]


section LocalLifting

variable {R X Y : Type} [CommRing R] [IsLocalRing R]
  [AddCommGroup X] [AddCommGroup Y] [Module R X] [Module R Y] (d : X →ₗ[R] Y)

/-- A relative Čech differential with finite cokernel and flat target
lifts every residue-field cycle when the residue differential is surjective. -/
theorem liftRelativeCechCycle_of_residueSurjective [Module.Flat R Y]
    [Module.Finite R (Y ⧸ LinearMap.range d)]
    (h : Function.Surjective (d.lTensor (IsLocalRing.ResidueField R)))
    (z : LinearMap.ker (d.lTensor (IsLocalRing.ResidueField R))) :
    ∃ x : LinearMap.ker d, (1 : IsLocalRing.ResidueField R) ⊗ₜ[R] x.val = z.val := by
  let k := IsLocalRing.ResidueField R
  have hQ : Subsingleton (Y ⧸ LinearMap.range d) :=
    IsLocalRing.subsingleton_tensorProduct.mp <|
      tensorCokernel_subsingleton_of_surjective d _ (LinearMap.range d).mkQ_surjective
        d.exact_map_mkQ_range h
  have hd : Function.Surjective d := by
    apply LinearMap.range_eq_top.mp
    by_contra hTop
    exact (not_nontrivial_iff_subsingleton.mpr hQ)
      (Submodule.Quotient.nontrivial_iff.mpr (by simpa [ne_comm] using hTop))
  let e := d.kerLTensorEquivOfSurjective hd k
  obtain ⟨x, hx⟩ := TensorProduct.mk_surjective R (LinearMap.ker d) k
    IsLocalRing.residue_surjective (e z)
  have hs : e.symm ((1 : k) ⊗ₜ[R] x) = z :=
    (congrArg e.symm hx).trans (e.symm_apply_apply z)
  refine ⟨x, ?_⟩
  simpa only [e, LinearMap.tensorKerEquivOfSurjective_symm_tmul]
    using (congrArg (fun w : (d.lTensor k).ker => w.val) hs)

end LocalLifting

section AlgebraMaps

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] [Algebra R A]
  [Algebra R B] [Algebra A B] [IsScalarTower R A B]

/-- A finite, finitely presented affine algebra map with flat
target over the original base is an isomorphism when its original residue-field
algebra maps are isomorphisms. -/
theorem affineAlgebra_bijective_of_relativeFibres [Module.Finite A B]
    [Algebra.FinitePresentation A B] [Module.Flat R B]
    (h : ∀ p : PrimeSpectrum R, Function.Bijective
      (Algebra.TensorProduct.map (AlgHom.id R p.asIdeal.ResidueField)
        (IsScalarTower.toAlgHom R A B))) :
    Function.Bijective (algebraMap A B) := by
  let : Module.FinitePresentation A B :=
    Module.FinitePresentation.of_finite_of_finitePresentation A B
  let f := Algebra.linearMap A B
  apply affineModule_bijective_of_relativeFibres (R := R) f
  intro p
  let k := p.asIdeal.ResidueField
  let t := Algebra.TensorProduct.map (AlgHom.id R k) (IsScalarTower.toAlgHom R A B)
  have ht : ∀ x : k ⊗[R] A, (f.restrictScalars R).lTensor k x = t x := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul x a => rfl
    | add x y hx hy => rw [map_add, hx, hy, map_add]
  change Function.Bijective ((f.restrictScalars R).lTensor k)
  rw [show ⇑((f.restrictScalars R).lTensor k) = ⇑t from funext ht]
  exact h p

end AlgebraMaps

end WP.AlgebraicGeometry
