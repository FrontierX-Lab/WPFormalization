import Mathlib.Algebra.Homology.Double
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.RingTheory.Finiteness.Projective

/-! Remove a genuine contractible identity summand from a two-term
cochain complex while retaining both original linear maps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace WP.AlgebraicGeometry

variable {R : Type} [CommRing R] {A B T : ModuleCat.{0} R}
  (d : A →ₗ[R] B)

private theorem h01 : (ComplexShape.up ℤ).Rel 0 1 := rfl
private theorem ne01 : (0 : ℤ) ≠ 1 := by decide

/-- The cochain complex of an actual supplied degree-zero difference,
concentrated in degrees zero and one. -/
def actualTwoTermCochain : CochainComplex (ModuleCat.{0} R) ℤ :=
  double (ModuleCat.ofHom d) h01

private abbrev Z := actualTwoTermCochain d
private abbrev D : (T × A) →ₗ[R] (T × B) := (LinearMap.id : T →ₗ[R] T).prodMap d
private abbrev K := actualTwoTermCochain (A := ModuleCat.of R (T × A))
  (B := ModuleCat.of R (T × B)) (D (T := T) d)
private abbrev Z₀ := doubleXIso₀ (ModuleCat.ofHom d) h01
private abbrev Z₁ := doubleXIso₁ (ModuleCat.ofHom d) h01 ne01
private abbrev K₀ := doubleXIso₀ (ModuleCat.ofHom (D (T := T) d)) h01
private abbrev K₁ := doubleXIso₁ (ModuleCat.ofHom (D (T := T) d)) h01 ne01

private def i₀ : A ⟶ (K (T := T) d).X 0 :=
  ModuleCat.ofHom (LinearMap.inr R T A) ≫ (K₀ (T := T) d).inv

private def i₁ : B ⟶ (K (T := T) d).X 1 :=
  ModuleCat.ofHom (LinearMap.inr R T B) ≫ (K₁ (T := T) d).inv

private def p₀ : ModuleCat.of R (T × A) ⟶ (Z d).X 0 :=
  ModuleCat.ofHom (LinearMap.snd R T A) ≫ (Z₀ d).inv

private def p₁ : ModuleCat.of R (T × B) ⟶ (Z d).X 1 :=
  ModuleCat.ofHom (LinearMap.snd R T B) ≫ (Z₁ d).inv

private theorem i_comm :
    i₀ (T := T) d ≫ (K (T := T) d).d 0 1 = ModuleCat.ofHom d ≫ i₁ (T := T) d := by
  rw [show (K (T := T) d).d 0 1 = (K₀ (T := T) d).hom ≫
      ModuleCat.ofHom (D (T := T) d) ≫ (K₁ (T := T) d).inv from
    double_d _ h01 ne01]
  simp only [i₀, i₁, Category.assoc, Iso.inv_hom_id_assoc]
  rfl

private theorem p_comm :
    p₀ (T := T) d ≫ (Z d).d 0 1 = ModuleCat.ofHom (D (T := T) d) ≫ p₁ (T := T) d := by
  rw [show (Z d).d 0 1 = (Z₀ d).hom ≫ ModuleCat.ofHom d ≫ (Z₁ d).inv from
    double_d _ h01 ne01]
  simp only [p₀, p₁, Category.assoc, Iso.inv_hom_id_assoc]
  rfl

private def incl : Z d ⟶ K (T := T) d :=
  mkHomFromDouble h01 ne01 (i₀ (T := T) d) (i₁ (T := T) d) (i_comm (T := T) d)
    (fun k _ => by
      change _ ≫ (double _ h01).d 1 k = 0
      rw [double_d_eq_zero₀ _ _ _ _ ne01.symm, comp_zero])

private def proj : K (T := T) d ⟶ Z d :=
  mkHomFromDouble h01 ne01 (p₀ (T := T) d) (p₁ (T := T) d) (p_comm (T := T) d)
    (fun k _ => by
      change _ ≫ (double _ h01).d 1 k = 0
      rw [double_d_eq_zero₀ _ _ _ _ ne01.symm, comp_zero])

private theorem incl_proj : incl (T := T) d ≫ proj (T := T) d = 𝟙 (Z d) := by
  apply from_double_hom_ext
  · simp only [comp_f, id_f, incl, proj, mkHomFromDouble_f₀, i₀, p₀, Category.assoc,
      Iso.inv_hom_id_assoc]
    have h : ModuleCat.ofHom (LinearMap.inr R T A) ≫ ModuleCat.ofHom (LinearMap.snd R T A) =
        𝟙 A := rfl
    rw [← Category.assoc _ _ (Z₀ d).inv, h, Category.id_comp, Iso.hom_inv_id]
    rfl
  · simp only [comp_f, id_f, incl, proj, mkHomFromDouble_f₁, i₁, p₁, Category.assoc,
      Iso.inv_hom_id_assoc]
    have h : ModuleCat.ofHom (LinearMap.inr R T B) ≫ ModuleCat.ofHom (LinearMap.snd R T B) =
        𝟙 B := rfl
    rw [← Category.assoc _ _ (Z₁ d).inv, h, Category.id_comp, Iso.hom_inv_id]
    rfl

private def identityContract :
    (K (T := T) d).X 1 ⟶ (K (T := T) d).X 0 :=
  (K₁ (T := T) d).hom ≫ ModuleCat.ofHom
    ((LinearMap.inl R T A).comp (LinearMap.fst R T B)) ≫ (K₀ (T := T) d).inv

private def contractingHom (i j : ℤ) : (K (T := T) d).X i ⟶ (K (T := T) d).X j :=
  if hi : i = 1 then
    if hj : j = 0 then
      eqToHom (congrArg (K (T := T) d).X hi) ≫ identityContract (T := T) d ≫
        eqToHom (congrArg (K (T := T) d).X hj.symm)
    else 0
  else 0

private theorem contractingHom_zero (i j : ℤ) (h : ¬ (ComplexShape.up ℤ).Rel j i) :
    contractingHom (T := T) d i j = 0 := by
  by_cases hi : i = 1
  · subst i
    by_cases hj : j = 0
    · subst j
      exact (h h01).elim
    · simp [contractingHom, hj]
  · simp [contractingHom, hi]

private theorem contractingHom_comm (i : ℤ) :
    (𝟙 (K (T := T) d) : K (T := T) d ⟶ K (T := T) d).f i =
      dNext i (contractingHom (T := T) d) + prevD i (contractingHom (T := T) d) +
        (proj (T := T) d ≫ incl (T := T) d).f i := by
  have hc : contractingHom (T := T) d 1 0 = identityContract (T := T) d := by
    simp [contractingHom]
  by_cases h₀ : i = 0
  · subst i
    have hz : contractingHom (T := T) d 0 (-1) = 0 := by simp [contractingHom]
    have hm : (ComplexShape.up ℤ).Rel (-1) 0 := rfl
    rw [dNext_eq _ h01, prevD_eq _ hm, hc, hz]
    simp only [id_f, zero_comp, add_zero, comp_f, incl, proj, mkHomFromDouble_f₀,
      p₀, i₀, Category.assoc, Iso.inv_hom_id_assoc]
    rw [show (K (T := T) d).d 0 1 = (K₀ (T := T) d).hom ≫
        ModuleCat.ofHom (D (T := T) d) ≫ (K₁ (T := T) d).inv from
      double_d _ h01 ne01]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply (K₀ (T := T) d).toLinearEquiv.injective
    simp only [identityContract, Category.assoc, Iso.inv_hom_id_assoc,
      ModuleCat.hom_add, ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.add_apply,
      LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply]
    simp only [D, LinearMap.prodMap_apply, LinearMap.id_apply, LinearMap.inl_apply,
      LinearMap.fst_apply, LinearMap.inr_apply, LinearMap.snd_apply]
    let e := (K₀ (T := T) d).toLinearEquiv
    change e x = e (e.symm ((e x).1, 0) + e.symm (0, (e x).2))
    rw [map_add, e.apply_symm_apply, e.apply_symm_apply]
    exact Prod.ext (add_zero _).symm (zero_add _).symm
  · by_cases h₁ : i = 1
    · subst i
      have hp : (ComplexShape.up ℤ).Rel 1 2 := rfl
      have hz : contractingHom (T := T) d 2 1 = 0 := by simp [contractingHom]
      rw [dNext_eq _ hp, prevD_eq _ h01, hc, hz]
      simp only [id_f, comp_zero, zero_add, comp_f, incl, proj, mkHomFromDouble_f₁,
        p₁, i₁, Category.assoc, Iso.inv_hom_id_assoc]
      rw [show (K (T := T) d).d 0 1 = (K₀ (T := T) d).hom ≫
          ModuleCat.ofHom (D (T := T) d) ≫ (K₁ (T := T) d).inv from
        double_d _ h01 ne01]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply (K₁ (T := T) d).toLinearEquiv.injective
      simp only [identityContract, Category.assoc, Iso.inv_hom_id_assoc,
        ModuleCat.hom_add, ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.add_apply,
        LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply]
      simp only [D, LinearMap.prodMap_apply, LinearMap.id_apply, LinearMap.inl_apply,
        LinearMap.fst_apply, LinearMap.inr_apply, LinearMap.snd_apply, map_zero]
      let e := (K₁ (T := T) d).toLinearEquiv
      change e x = e (e.symm ((e x).1, 0) + e.symm (0, (e x).2))
      rw [map_add, e.apply_symm_apply, e.apply_symm_apply]
      exact Prod.ext (add_zero _).symm (zero_add _).symm
    · exact (isZero_double_X _ h01 _ h₀ h₁).eq_of_src _ _

/-- The explicit inclusion of the projective remainder is a homotopy
equivalence with the original split two-term difference complex. -/
def actualTwoTermCochain_splitHomotopyEquiv :
    HomotopyEquiv (Z d) (K (T := T) d) where
  hom := incl (T := T) d
  inv := proj (T := T) d
  homotopyHomInvId := Homotopy.ofEq (incl_proj (T := T) d)
  homotopyInvHomId := (show Homotopy (𝟙 (K (T := T) d))
      (proj (T := T) d ≫ incl (T := T) d) from
    ⟨contractingHom (T := T) d, contractingHom_zero (T := T) d,
      contractingHom_comm (T := T) d⟩).symm

/-- An actual complex vanishing off zero and one is isomorphic to the
two-term complex of its original degree-zero differential in any two
specified coefficient equivalences. -/
def actualTwoTermCochain_isoOfConcentrated (C : CochainComplex (ModuleCat.{0} R) ℤ)
    (hZero : ∀ n, n ≠ 0 → n ≠ 1 → IsZero (C.X n))
    (e₀ : A ≃ₗ[R] C.X 0) (e₁ : B ≃ₗ[R] C.X 1)
    (h : ∀ x, C.d 0 1 (e₀ x) = e₁ (d x)) :
    actualTwoTermCochain d ≅ C := by
  let φ₀ := e₀.toModuleIso.hom
  let φ₁ := e₁.toModuleIso.hom
  have hφ : φ₀ ≫ C.d 0 1 = ModuleCat.ofHom d ≫ φ₁ := by
    apply ModuleCat.hom_ext
    exact LinearMap.ext h
  let φ := mkHomFromDouble h01 ne01 φ₀ φ₁ hφ (fun n hn => by
    have hn' : n = 2 := ComplexShape.next_eq (ComplexShape.up ℤ) hn
      (show (ComplexShape.up ℤ).Rel 1 2 from rfl)
    exact (hZero n (by omega) (by omega)).eq_of_tgt _ _)
  letI (n : ℤ) : IsIso (φ.f n) := by
    by_cases hz : n = 0
    · subst n
      rw [show φ.f 0 = (Z₀ d).hom ≫ φ₀ from mkHomFromDouble_f₀ _ _ _ _ _ _]
      infer_instance
    · by_cases ho : n = 1
      · subst n
        rw [show φ.f 1 = (Z₁ d).hom ≫ φ₁ from mkHomFromDouble_f₁ _ _ _ _ _ _]
        infer_instance
      · exact (isZero_double_X _ h01 n hz ho).isIso (hZero n hz ho) _
  letI : IsIso φ := HomologicalComplex.Hom.isIso_of_components φ
  exact asIso φ

/-- Outside the two actual terms the two-term complex has the
zero coefficient module. -/
theorem actualTwoTermCochain_bounded (n : ℤ) (hn : 2 ≤ n) :
    Subsingleton ((actualTwoTermCochain d).X n) :=
  ModuleCat.isZero_iff_subsingleton.mp (isZero_double_X _ h01 n (by omega) (by omega))

/-- The actual two-term complex of a finite projective linear map has
finite projective coefficient modules in all integer degrees. -/
theorem actualTwoTermCochain_finiteProjective
    [Module.Finite R A] [Module.Projective R A] [Module.Finite R B] [Module.Projective R B]
    (n : ℤ) :
    Module.Finite R ((actualTwoTermCochain d).X n) ∧
      Module.Projective R ((actualTwoTermCochain d).X n) := by
  by_cases h₀ : n = 0
  · subst n
    let e := (Z₀ d).toLinearEquiv.symm
    exact ⟨Module.Finite.equiv e, Module.Projective.of_equiv e⟩
  · by_cases h₁ : n = 1
    · subst n
      let e := (Z₁ d).toLinearEquiv.symm
      exact ⟨Module.Finite.equiv e, Module.Projective.of_equiv e⟩
    · let : Subsingleton ((actualTwoTermCochain d).X n) :=
        ModuleCat.isZero_iff_subsingleton.mp (isZero_double_X _ h01 n h₀ h₁)
      let : Module.Free R ((actualTwoTermCochain d).X n) := Module.Free.of_subsingleton R _
      exact ⟨inferInstance, inferInstance⟩

end WP.AlgebraicGeometry
