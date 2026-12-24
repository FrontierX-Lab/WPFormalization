import Papers.WP.Proof.Topology.RationalCircleHomology

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CategoryTheory.Limits Set Metric
open WP.Topology

namespace WP.Topology.RationalDiskBoundary

abbrev disk := RationalHomology.unitDisk 2
abbrev boundarySet : Set disk := {x | ‖x.val‖ = 1}
abbrev boundary := boundarySet
abbrev diskPair : TopPair.{0} := TopPair.ofSubset (X := TopCat.of disk) boundarySet

def boundarySphereHomeomorph : boundary ≃ₜ sphere (0 : Fin 2 → ℝ) 1 where
  toFun x := ⟨x.val.val, mem_sphere_zero_iff_norm.mpr x.property⟩
  invFun x := ⟨⟨x.val, mem_closedBall_zero_iff.mpr
    (mem_sphere_zero_iff_norm.mp x.property).le⟩, mem_sphere_zero_iff_norm.mp x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def boundaryCircleHomeomorph : boundary ≃ₜ RationalCircle.circle :=
  boundarySphereHomeomorph.trans RationalCircle.circleBoundaryHomeomorph.symm

def boundaryHomologyIso (n : ℕ) :
    RationalHomology.group boundary n ≅ RationalHomology.group RationalCircle.circle n :=
  RationalHomology.homotopyEquivIso boundaryCircleHomeomorph.toHomotopyEquiv n

def boundaryH0Iso : RationalHomology.group boundary 0 ≅ RationalHomology.coefficient := by
  let e := boundaryHomologyIso 0 ≪≫ RationalCircle.circleH0Iso
  have he : e.hom = (TopCat.of boundary).singularHomology₀ε RationalHomology.coefficient :=
    RationalHomology.augmentation_naturality
      ⟨boundaryCircleHomeomorph, boundaryCircleHomeomorph.continuous⟩
  have : IsIso ((TopCat.of boundary).singularHomology₀ε RationalHomology.coefficient) := by
    rw [← he]
    infer_instance
  exact asIso ((TopCat.of boundary).singularHomology₀ε RationalHomology.coefficient)

@[simp] lemma boundaryH0Iso_hom : boundaryH0Iso.hom =
    (TopCat.of boundary).singularHomology₀ε RationalHomology.coefficient := rfl

def boundaryH1Iso : RationalHomology.group boundary 1 ≅ RationalHomology.coefficient :=
  boundaryHomologyIso 1 ≪≫ RationalCircle.circleH1Iso

lemma boundary_higher_isZero (n : ℕ) (hn : 2 ≤ n) :
    IsZero (RationalHomology.group boundary n) :=
  (RationalCircle.circle_higher_isZero n hn).of_iso (boundaryHomologyIso n)

lemma boundary_finite (n : ℕ) : Module.Finite ℚ (RationalHomology.group boundary n) := by
  let := RationalCircle.circle_finite n
  exact (boundaryHomologyIso n).symm.toLinearEquiv.finiteDimensional

lemma boundary_finrank (n : ℕ) : Module.finrank ℚ (RationalHomology.group boundary n) =
    if n = 0 ∨ n = 1 then 1 else 0 := by
  have := boundary_finite n
  rw [(boundaryHomologyIso n).toLinearEquiv.finrank_eq]
  exact RationalCircle.circle_finrank n

/-- The actual relative LES connecting map is an isomorphism in degree two. -/
def relativeDeltaIso : RelativeSingular.group diskPair 2 ≅ RationalHomology.group boundary 1 :=
  (RelativeSingular.chain_shortExact diskPair).δIso 2 1 rfl
    (RationalHomology.unitDisk_positive_isZero 2 2 (by decide))
    (RationalHomology.unitDisk_positive_isZero 2 1 (by decide))

@[simp] lemma relativeDeltaIso_hom : relativeDeltaIso.hom =
    RelativeSingular.δ diskPair 1 := rfl

def relativeH2Iso : RelativeSingular.group diskPair 2 ≅ RationalHomology.coefficient :=
  relativeDeltaIso ≪≫ boundaryH1Iso

def boundaryGenerator : RationalHomology.group boundary 1 := boundaryH1Iso.inv 1
def relativeGenerator : RelativeSingular.group diskPair 2 := relativeH2Iso.inv 1

/-- Delta normalization only; this does not assert a geometric positive orientation. -/
lemma delta_generator : RelativeSingular.δ diskPair 1 relativeGenerator = boundaryGenerator :=
  relativeDeltaIso.inv_hom_id_apply (boundaryH1Iso.inv 1)

lemma inclusion_augmentation : RelativeSingular.inclusionMap diskPair 0 ≫
    (RationalHomology.unitDiskH0Iso 2).hom = boundaryH0Iso.hom :=
  RationalHomology.augmentation_naturality ⟨Subtype.val, continuous_subtype_val⟩

lemma inclusion_zero_isIso : IsIso (RelativeSingular.inclusionMap diskPair 0) := by
  have : IsIso (RelativeSingular.inclusionMap diskPair 0 ≫
      (RationalHomology.unitDiskH0Iso 2).hom) := by
    rw [inclusion_augmentation]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (RationalHomology.unitDiskH0Iso 2).hom

lemma relative_zero_isZero : IsZero (RelativeSingular.group diskPair 0) := by
  have := inclusion_zero_isIso
  have hp : RelativeSingular.π diskPair 0 = 0 := by
    apply (cancel_epi (RelativeSingular.inclusionMap diskPair 0)).mp
    simp only [RelativeSingular.inclusionMap_comp_π, comp_zero]
  exact IsZero.of_epi_eq_zero _ hp

lemma relative_one_isZero : IsZero (RelativeSingular.group diskPair 1) := by
  have := inclusion_zero_isIso
  have hd : RelativeSingular.δ diskPair 0 = 0 := by
    apply (cancel_mono (RelativeSingular.inclusionMap diskPair 0)).mp
    simp only [RelativeSingular.δ_comp_inclusionMap, zero_comp]
  have : Mono (RelativeSingular.δ diskPair 0) :=
    (RelativeSingular.exact_at_relative diskPair 0).mono_g
      ((RationalHomology.unitDisk_positive_isZero 2 1 (by decide)).eq_of_src _ _)
  exact IsZero.of_mono_eq_zero _ hd

lemma relative_other_isZero (n : ℕ) (hn : n ≠ 2) :
    IsZero (RelativeSingular.group diskPair n) := by
  rcases n with _ | _ | n
  · exact relative_zero_isZero
  · exact relative_one_isZero
  · exact (RelativeSingular.exact_at_relative diskPair (n + 1)).isZero_of_both_isZero
      (RationalHomology.unitDisk_positive_isZero 2 (n + 2) (by omega))
      (boundary_higher_isZero (n + 1) (by omega))

lemma relative_finite (n : ℕ) : Module.Finite ℚ (RelativeSingular.group diskPair n) := by
  by_cases hn : n = 2
  · subst n
    exact relativeH2Iso.symm.toLinearEquiv.finiteDimensional
  · let : Subsingleton (RelativeSingular.group diskPair n) :=
      ModuleCat.isZero_iff_subsingleton.mp (relative_other_isZero n hn)
    infer_instance

lemma relative_finrank (n : ℕ) : Module.finrank ℚ (RelativeSingular.group diskPair n) =
    if n = 2 then 1 else 0 := by
  have := relative_finite n
  by_cases hn : n = 2
  · subst n
    rw [relativeH2Iso.toLinearEquiv.finrank_eq]
    simp
  · let : Subsingleton (RelativeSingular.group diskPair n) :=
      ModuleCat.isZero_iff_subsingleton.mp (relative_other_isZero n hn)
    simpa only [ite_eq_right_iff.mpr (fun h => (hn h).elim)] using
      (Module.finrank_zero_of_subsingleton :
        Module.finrank ℚ (RelativeSingular.group diskPair n) = 0)

end WP.Topology.RationalDiskBoundary
