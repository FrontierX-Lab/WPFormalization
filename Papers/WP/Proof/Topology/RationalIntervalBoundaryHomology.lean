import Papers.WP.Proof.Topology.RationalContractibleHomology
import Papers.WP.Proof.Topology.RationalRelativeSingularLES
import Mathlib.Topology.Separation.Basic
import Mathlib.Tactic.FinCases

noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits Set Metric
namespace WP.Topology.RationalInterval

open WP.Topology

abbrev D1 := RationalHomology.unitDisk 1
abbrev boundarySet : Set D1 := {x | ‖x.val‖ = 1}
abbrev S0 := boundarySet
abbrev intervalPair : TopPair.{0} := TopPair.ofSubset (X := TopCat.of D1) boundarySet

def endpointValue (j : Fin 2) : ℝ := if j = 0 then -1 else 1

lemma endpointValue_norm (j : Fin 2) : ‖endpointValue j‖ = 1 := by
  fin_cases j <;> norm_num [endpointValue]

/-- The minus endpoint is 0, the plus endpoint is 1. -/
def endpoint (j : Fin 2) : S0 :=
  ⟨⟨fun _ ↦ endpointValue j, by
    simpa [RationalHomology.unitDisk, mem_closedBall, dist_zero_right] using
      (endpointValue_norm j).le⟩, by simpa using endpointValue_norm j⟩

lemma boundary_coordinate (x : S0) : ‖x.val.val 0‖ = 1 := by
  have he : x.val.val = fun _ ↦ x.val.val 0 := by
    funext i
    have : i = 0 := Subsingleton.elim _ _
    rw [this]
  have h := x.property
  change ‖x.val.val‖ = 1 at h
  rw [he] at h
  simpa using h

lemma endpoint_bijective : Function.Bijective endpoint := by
  constructor
  · intro i j h
    have hh := congrArg (fun x : S0 ↦ x.val.val 0) h
    fin_cases i <;> fin_cases j <;>
      first | rfl | norm_num [endpoint, endpointValue] at hh
  · intro x
    have hx := boundary_coordinate x
    have hsq : (x.val.val 0) ^ 2 = 1 := by
      have h := congrArg (fun r : ℝ ↦ r ^ 2) hx
      simpa [Real.norm_eq_abs, sq_abs] using h
    have hp : x.val.val 0 = 1 ∨ x.val.val 0 = -1 := by
      rcases eq_or_eq_neg_of_sq_eq_sq (x.val.val 0) 1 (by simpa using hsq) with h | h
      · exact Or.inl h
      · exact Or.inr h
    rcases hp with hp | hp
    · refine ⟨1, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      simp [endpoint, endpointValue, hi, hp]
    · refine ⟨0, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      simp [endpoint, endpointValue, hi, hp]

instance boundary_finite : Finite S0 := Finite.of_surjective endpoint endpoint_bijective.2
instance boundary_discrete : DiscreteTopology S0 := inferInstance

def boundaryHomeomorph : Fin 2 ≃ₜ S0 :=
  (Equiv.ofBijective endpoint endpoint_bijective).toHomeomorphOfDiscrete

@[simp] theorem boundaryHomeomorph_apply (j : Fin 2) : boundaryHomeomorph j = endpoint j := rfl

/-- The boundary as a nested subtype is the original sphere model, with its actual topology. -/
def boundarySphereHomeomorph : S0 ≃ₜ sphere (0 : Fin 1 → ℝ) 1 where
  toFun x := ⟨x.val.val, mem_sphere_zero_iff_norm.mpr x.property⟩
  invFun x := ⟨⟨x.val, by
    exact mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp x.property).le⟩,
      mem_sphere_zero_iff_norm.mp x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The coordinates come from the genuine homeomorphism, through actual induced H0 maps. -/
def boundaryH0Iso : RationalHomology.group S0 0 ≅ ModuleCat.of ℚ (Fin 2 → ℚ) :=
  RationalHomology.homotopyEquivIso boundaryHomeomorph.symm.toHomotopyEquiv 0 ≪≫
    RationalHomology.zeroFiniteIso (Fin 2)

@[reassoc] theorem endpoint_boundaryH0Iso (j : Fin 2) :
    RationalHomology.pointClass S0 (endpoint j) ≫ boundaryH0Iso.hom =
      ModuleCat.ofHom (RationalHomology.coordinateSingle (Fin 2) j) := by
  rw [boundaryH0Iso, Iso.trans_hom, ← Category.assoc,
    RationalHomology.homotopyEquivIso_hom, RationalHomology.pointClass_map]
  have h : boundaryHomeomorph.symm (endpoint j) = j := boundaryHomeomorph.symm_apply_apply j
  change RationalHomology.pointClass (Fin 2) (boundaryHomeomorph.symm (endpoint j)) ≫ _ = _
  rw [h]
  exact RationalHomology.pointClass_zeroFiniteIso (Fin 2) j

/-- Under the actual coordinates, the endpoint inclusion is summation. -/
@[reassoc] theorem inclusion_sum :
    RelativeSingular.inclusionMap intervalPair 0 ≫ (RationalHomology.unitDiskH0Iso 1).hom =
      boundaryH0Iso.hom ≫ ModuleCat.ofHom (RationalHomology.sumCoordinates (Fin 2)) := by
  change RationalHomology.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S0, D1)) 0 ≫
    (TopCat.of D1).singularHomology₀ε RationalHomology.coefficient = _
  apply RationalHomology.pointClass_hom_ext S0
  intro x
  obtain ⟨j, rfl⟩ := endpoint_bijective.2 x
  rw [endpoint_boundaryH0Iso_assoc]
  rw [← Category.assoc, RationalHomology.pointClass_map,
    RationalHomology.pointClass_augmentation]
  simp [← ModuleCat.ofHom_comp]

lemma sumCoordinates_two (x : Fin 2 → ℚ) :
    RationalHomology.sumCoordinates (Fin 2) x = x 0 + x 1 := by
  have hx : x = RationalHomology.coordinateSingle (Fin 2) 0 (x 0) +
      RationalHomology.coordinateSingle (Fin 2) 1 (x 1) := by
    ext j
    fin_cases j <;> simp [RationalHomology.coordinateSingle]
  have h0 := congrArg (fun f : ℚ →ₗ[ℚ] ℚ ↦ f (x 0))
    (RationalHomology.sumCoordinates_single (Fin 2) 0)
  have h1 := congrArg (fun f : ℚ →ₗ[ℚ] ℚ ↦ f (x 1))
    (RationalHomology.sumCoordinates_single (Fin 2) 1)
  calc
    _ = RationalHomology.sumCoordinates (Fin 2)
        (RationalHomology.coordinateSingle (Fin 2) 0 (x 0) +
        RationalHomology.coordinateSingle (Fin 2) 1 (x 1)) := congrArg _ hx
    _ = x 0 + x 1 := by rw [map_add]; exact congrArg₂ (· + ·) h0 h1

/-- Actual LES boundary, expressed in the original two endpoint coordinates. -/
def deltaCoordinates : RelativeSingular.group intervalPair 1 →ₗ[ℚ] (Fin 2 → ℚ) :=
  boundaryH0Iso.hom.hom.comp (RelativeSingular.δ intervalPair 0).hom

lemma deltaCoordinates_sum (x : RelativeSingular.group intervalPair 1) :
    RationalHomology.sumCoordinates (Fin 2) (deltaCoordinates x) = 0 := by
  have h : RelativeSingular.δ intervalPair 0 ≫ boundaryH0Iso.hom ≫
      ModuleCat.ofHom (RationalHomology.sumCoordinates (Fin 2)) = 0 := by
    rw [← inclusion_sum, ← Category.assoc, RelativeSingular.δ_comp_inclusionMap, zero_comp]
  exact congrArg (fun k : RelativeSingular.group intervalPair 1 ⟶ RationalHomology.coefficient =>
    k x) h

lemma deltaCoordinates_injective : Function.Injective deltaCoordinates := by
  have hm : Mono (RelativeSingular.δ intervalPair 0) :=
    (RelativeSingular.exact_at_relative intervalPair 0).mono_g
      ((RationalHomology.unitDisk_positive_isZero 1 1 (by decide)).eq_zero_of_src
        (RelativeSingular.π intervalPair 1))
  have hi := (ModuleCat.mono_iff_injective (RelativeSingular.δ intervalPair 0)).mp hm
  exact boundaryH0Iso.toLinearEquiv.injective.comp hi

def deltaKernelMap : RelativeSingular.group intervalPair 1 →ₗ[ℚ]
    LinearMap.ker (RationalHomology.sumCoordinates (Fin 2)) :=
  deltaCoordinates.codRestrict _ deltaCoordinates_sum

lemma deltaKernelMap_bijective : Function.Bijective deltaKernelMap := by
  constructor
  · intro x y h
    exact deltaCoordinates_injective (congrArg Subtype.val h)
  · intro v
    let y := boundaryH0Iso.inv v.val
    have hy : RelativeSingular.inclusionMap intervalPair 0 y = 0 := by
      apply (RationalHomology.unitDiskH0Iso 1).toLinearEquiv.injective
      have h : (RelativeSingular.inclusionMap intervalPair 0 ≫
          (RationalHomology.unitDiskH0Iso 1).hom) y = 0 := by
        rw [inclusion_sum]
        change RationalHomology.sumCoordinates (Fin 2) (boundaryH0Iso.hom y) = 0
        simp [y]
      change (RationalHomology.unitDiskH0Iso 1).hom
        (RelativeSingular.inclusionMap intervalPair 0 y) =
          (RationalHomology.unitDiskH0Iso 1).hom 0
      change (RationalHomology.unitDiskH0Iso 1).hom
        (RelativeSingular.inclusionMap intervalPair 0 y) = 0 at h
      simpa only [map_zero] using h
    obtain ⟨x, hx⟩ := (ShortComplex.moduleCat_exact_iff _).mp
      (RelativeSingular.exact_at_subspace intervalPair 0) y hy
    refine ⟨x, ?_⟩
    apply Subtype.ext
    change boundaryH0Iso.hom (RelativeSingular.δ intervalPair 0 x) = v.val
    rw [hx]
    simp [y]

/-- This isomorphism is derived from actual LES mono/exactness, not a rank assumption. -/
def deltaKernelEquiv : RelativeSingular.group intervalPair 1 ≃ₗ[ℚ]
    LinearMap.ker (RationalHomology.sumCoordinates (Fin 2)) :=
  LinearEquiv.ofBijective deltaKernelMap deltaKernelMap_bijective

/-- The endpoint-difference coordinate is chosen with plus minus minus orientation. -/
def differenceEquiv : ℚ ≃ₗ[ℚ] LinearMap.ker (RationalHomology.sumCoordinates (Fin 2)) where
  toFun t := ⟨![-t, t], by rw [LinearMap.mem_ker, sumCoordinates_two]; simp⟩
  invFun x := x.val 1
  left_inv _ := rfl
  right_inv x := by
    apply Subtype.ext
    funext j
    fin_cases j
    · have h := x.property
      rw [LinearMap.mem_ker, sumCoordinates_two] at h
      change -x.val 1 = x.val 0
      linarith
    · rfl
  map_add' a b := by
    apply Subtype.ext
    funext j
    fin_cases j
    · change -(a + b) = -a + -b
      ring
    · rfl
  map_smul' a b := by
    apply Subtype.ext
    funext j
    fin_cases j
    · change -(a * b) = a * -b
      ring
    · rfl

/-- The actual relative singular H1 of the closed interval and its boundary is ℚ. -/
def relativeH1Iso : RelativeSingular.group intervalPair 1 ≅ RationalHomology.coefficient :=
  (deltaKernelEquiv.trans differenceEquiv.symm).toModuleIso

/-- The selected generator is the unique actual relative class with boundary e+−e-. -/
def relativeGenerator : RelativeSingular.group intervalPair 1 := relativeH1Iso.inv 1

lemma delta_generator_coordinates : deltaCoordinates relativeGenerator = ![-1, 1] := by
  have h := (deltaKernelEquiv.trans differenceEquiv.symm).apply_symm_apply (1 : ℚ)
  change differenceEquiv.symm (deltaKernelEquiv relativeGenerator) = 1 at h
  have hh := congrArg differenceEquiv h
  simp only [LinearEquiv.apply_symm_apply] at hh
  change (deltaKernelEquiv relativeGenerator).val = (differenceEquiv 1).val
  exact congrArg Subtype.val hh

/-- The actual boundary is the plus endpoint class minus the minus endpoint class. -/
lemma delta_generator : RelativeSingular.δ intervalPair 0 relativeGenerator =
    RationalHomology.pointClass S0 (endpoint 1) 1 -
      RationalHomology.pointClass S0 (endpoint 0) 1 := by
  apply boundaryH0Iso.toLinearEquiv.injective
  change deltaCoordinates relativeGenerator = _
  rw [delta_generator_coordinates]
  have hp : boundaryH0Iso.hom (RationalHomology.pointClass S0 (endpoint 1) 1) =
      RationalHomology.coordinateSingle (Fin 2) 1 1 :=
    congrArg (fun f : RationalHomology.coefficient ⟶ ModuleCat.of ℚ (Fin 2 → ℚ) =>
      f 1) (endpoint_boundaryH0Iso 1)
  have hm : boundaryH0Iso.hom (RationalHomology.pointClass S0 (endpoint 0) 1) =
      RationalHomology.coordinateSingle (Fin 2) 0 1 :=
    congrArg (fun f : RationalHomology.coefficient ⟶ ModuleCat.of ℚ (Fin 2 → ℚ) =>
      f 1) (endpoint_boundaryH0Iso 0)
  rw [map_sub]
  change ![-1, 1] = boundaryH0Iso.hom (RationalHomology.pointClass S0 (endpoint 1) 1) -
    boundaryH0Iso.hom (RationalHomology.pointClass S0 (endpoint 0) 1)
  rw [hp, hm]
  ext j
  fin_cases j <;> simp [RationalHomology.coordinateSingle]

lemma inclusion_zero_epi : Epi (RelativeSingular.inclusionMap intervalPair 0) := by
  have hs : Function.Surjective (RationalHomology.sumCoordinates (Fin 2)) := by
    intro t
    refine ⟨![t, 0], ?_⟩
    rw [sumCoordinates_two]
    simp
  have : Epi (ModuleCat.ofHom (RationalHomology.sumCoordinates (Fin 2))) :=
    (ModuleCat.epi_iff_surjective _).mpr hs
  have : Epi (RelativeSingular.inclusionMap intervalPair 0 ≫
      (RationalHomology.unitDiskH0Iso 1).hom) := by rw [inclusion_sum]; infer_instance
  exact (epi_comp_iff_of_isIso (RelativeSingular.inclusionMap intervalPair 0)
    (RationalHomology.unitDiskH0Iso 1).hom).mp inferInstance

lemma relative_zero_isZero : IsZero (RelativeSingular.group intervalPair 0) := by
  let : Epi (RelativeSingular.inclusionMap intervalPair 0) := inclusion_zero_epi
  have hp : RelativeSingular.π intervalPair 0 = 0 := by
    apply (cancel_epi (RelativeSingular.inclusionMap intervalPair 0)).mp
    simp only [RelativeSingular.inclusionMap_comp_π, comp_zero]
  exact IsZero.of_epi_eq_zero _ hp

/-- Every degree other than one is a genuine zero object, not merely finrank zero. -/
lemma relative_other_isZero (n : ℕ) (hn : n ≠ 1) :
    IsZero (RelativeSingular.group intervalPair n) := by
  cases n with
  | zero => exact relative_zero_isZero
  | succ n =>
    have hn0 : n ≠ 0 := by omega
    exact (RelativeSingular.exact_at_relative intervalPair n).isZero_of_both_isZero
      (RationalHomology.unitDisk_positive_isZero 1 (n + 1) (by omega))
      (RationalHomology.isZero_positive_of_totallyDisconnected S0 n hn0)

lemma relative_finite (n : ℕ) : Module.Finite ℚ (RelativeSingular.group intervalPair n) := by
  by_cases hn : n = 1
  · subst n
    exact relativeH1Iso.symm.toLinearEquiv.finiteDimensional
  · let : Subsingleton (RelativeSingular.group intervalPair n) :=
      ModuleCat.isZero_iff_subsingleton.mp (relative_other_isZero n hn)
    infer_instance

lemma relative_finrank_one : Module.finrank ℚ (RelativeSingular.group intervalPair 1) = 1 := by
  rw [relativeH1Iso.toLinearEquiv.finrank_eq]
  exact Module.finrank_self ℚ

/-- Naturality retains the actual plus-minus endpoint boundary in any target pair. -/
lemma mapped_generator_boundary (P : TopPair.{0}) (f : intervalPair ⟶ P) :
    RelativeSingular.δ P 0 (RelativeSingular.map f 1 relativeGenerator) =
      RationalHomology.pointClass P.snd ((TopPair.Hom.snd f) (endpoint 1)) 1 -
      RationalHomology.pointClass P.snd ((TopPair.Hom.snd f) (endpoint 0)) 1 := by
  have h := congrArg (fun k : RelativeSingular.group intervalPair 1 ⟶
      RationalHomology.group P.snd 0 ↦ k relativeGenerator)
    (RelativeSingular.δ_naturality f 0)
  have hp : RationalHomology.map (TopPair.Hom.snd f).hom 0
      (RationalHomology.pointClass S0 (endpoint 1) 1) =
      RationalHomology.pointClass P.snd ((TopPair.Hom.snd f) (endpoint 1)) 1 :=
    congrArg (fun k : RationalHomology.coefficient ⟶ RationalHomology.group P.snd 0 ↦ k 1)
      (RationalHomology.pointClass_map (TopPair.Hom.snd f).hom (endpoint 1))
  have hm : RationalHomology.map (TopPair.Hom.snd f).hom 0
      (RationalHomology.pointClass S0 (endpoint 0) 1) =
      RationalHomology.pointClass P.snd ((TopPair.Hom.snd f) (endpoint 0)) 1 :=
    congrArg (fun k : RationalHomology.coefficient ⟶ RationalHomology.group P.snd 0 ↦ k 1)
      (RationalHomology.pointClass_map (TopPair.Hom.snd f).hom (endpoint 0))
  calc
    _ = RationalHomology.map (TopPair.Hom.snd f).hom 0
        (RelativeSingular.δ intervalPair 0 relativeGenerator) := h.symm
    _ = _ := by rw [delta_generator, map_sub, hp, hm]

lemma mapped_generator_boundary_loop (P : TopPair.{0}) (f : intervalPair ⟶ P)
    (h : (TopPair.Hom.snd f) (endpoint 1) = (TopPair.Hom.snd f) (endpoint 0)) :
    RelativeSingular.δ P 0 (RelativeSingular.map f 1 relativeGenerator) = 0 := by
  rw [mapped_generator_boundary P f, h, sub_self]

end WP.Topology.RationalInterval
