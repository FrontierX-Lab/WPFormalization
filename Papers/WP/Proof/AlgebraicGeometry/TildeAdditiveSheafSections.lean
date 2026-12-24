/-
Copyright (c) 2026 Naganori Yamaguchi. Released under Apache 2.0.
The coefficient-action construction is adapted from NYLL, fixed revision
0fbaf705e33806c8482dd85e169de005ba13d762,
Nyll/EtaleCohomology/Classical/ModuleCohomology.lean.
The actual tilde section maps and localization argument below use Mathlib's original objects.
-/
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Group.Commute.Units
import Mathlib.Tactic.Ring

/-! # The actual additive tilde sheaf and its coefficient action -/

noncomputable section

universe u v w t h

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry

namespace WP.AlgebraicGeometry.AffineH1

section Coefficients

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {A : Type t} [Ring A]
variable [J.HasSheafCompose (forget₂ (ModuleCat.{w} A) AddCommGrpCat.{w})]

/-- Forget only coefficients, retaining the original additive sheaf. -/
abbrev forgetCoefficients :
    Sheaf J (ModuleCat.{w} A) ⥤ Sheaf J AddCommGrpCat.{w} :=
  sheafCompose J (forget₂ (ModuleCat.{w} A) AddCommGrpCat.{w})

/-- Multiplication on the original coefficient sheaf, regarded as an additive endomorphism. -/
def coefficientAction (F : Sheaf J (ModuleCat.{w} A)) (a : A) :
    forgetCoefficients.obj F ⟶ forgetCoefficients.obj F :=
  ObjectProperty.homMk
    { app := fun U => AddCommGrpCat.ofHom
        { toFun := fun x => a • x
          map_zero' := smul_zero a
          map_add' := smul_add a }
      naturality := fun U V f => by
        apply AddCommGrpCat.hom_ext
        apply AddMonoidHom.ext
        intro x
        exact ((F.obj.map f).hom.map_smul a x).symm }

lemma coefficientAction_one (F : Sheaf J (ModuleCat.{w} A)) :
    coefficientAction F 1 = 𝟙 (forgetCoefficients.obj F) := by
  ext U x
  change F.obj.obj U at x
  change (1 : A) • (x : F.obj.obj U) = x
  exact one_smul A x

lemma coefficientAction_zero (F : Sheaf J (ModuleCat.{w} A)) :
    coefficientAction F 0 = 0 := by
  ext U x
  change F.obj.obj U at x
  change (0 : A) • (x : F.obj.obj U) = 0
  exact zero_smul A x

lemma coefficientAction_add (F : Sheaf J (ModuleCat.{w} A)) (a b : A) :
    coefficientAction F (a + b) = coefficientAction F a + coefficientAction F b := by
  ext U x
  change F.obj.obj U at x
  change (a + b) • (x : F.obj.obj U) = a • x + b • x
  exact add_smul a b x

lemma coefficientAction_mul (F : Sheaf J (ModuleCat.{w} A)) (a b : A) :
    coefficientAction F (a * b) = coefficientAction F b ≫ coefficientAction F a := by
  ext U x
  change F.obj.obj U at x
  change (a * b) • (x : F.obj.obj U) = a • (b • x)
  exact mul_smul a b x

variable [HasSheafify J AddCommGrpCat.{w}] [HasExt.{h} (Sheaf J AddCommGrpCat.{w})]

/-- The coefficient action on Mathlib's actual Ext-defined sheaf cohomology. -/
abbrev cohomologyModule (F : Sheaf J (ModuleCat.{w} A)) (n : ℕ) :
    Module A ((forgetCoefficients.obj F).H n) where
  smul a x := Sheaf.H.map (coefficientAction F a) n x
  one_smul x := by
    change Sheaf.H.map (coefficientAction F 1) n x = x
    rw [coefficientAction_one, Sheaf.H.map_id_apply]
  mul_smul a b x := by
    change Sheaf.H.map (coefficientAction F (a * b)) n x =
      Sheaf.H.map (coefficientAction F a) n (Sheaf.H.map (coefficientAction F b) n x)
    rw [coefficientAction_mul, Sheaf.H.map_comp_apply]
  smul_zero a := (Sheaf.H.map (coefficientAction F a) n).map_zero
  smul_add a x y := (Sheaf.H.map (coefficientAction F a) n).map_add x y
  add_smul a b x := by
    change Sheaf.H.map (coefficientAction F (a + b)) n x =
      Sheaf.H.map (coefficientAction F a) n x + Sheaf.H.map (coefficientAction F b) n x
    rw [coefficientAction_add, Sheaf.H.map_add_apply]
  zero_smul x := by
    change Sheaf.H.map (coefficientAction F 0) n x = 0
    rw [coefficientAction_zero]
    change (Sheaf.functorH J n).map 0 x = 0
    rw [Functor.map_zero]
    rfl

end Coefficients

section Localization

variable {A : Type u} [CommRing A]
variable {B C D : Type v} [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
variable [Module A B] [Module A C] [Module A D]

/-- Localizing at `g`, then restricting to localization at `g*f`, has the actual
clearing-denominator and kernel-torsion properties for `f`. -/
theorem away_restriction_conditions (g f : A) (a : B →ₗ[A] C) (b : B →ₗ[A] D)
    (r : C →ₗ[A] D) (comm : r.comp a = b)
    [IsLocalizedModule.Away g a] [IsLocalizedModule.Away (g * f) b] :
    (∀ y : D, ∃ (n : ℕ) (x : C), r x = f ^ n • y) ∧
      (∀ x : C, r x = 0 → ∃ n : ℕ, f ^ n • x = 0) := by
  have hgC : IsUnit (algebraMap A (Module.End A C) g) :=
    IsLocalizedModule.Away.isUnit_algebraMap a g
  have hgfD : IsUnit (algebraMap A (Module.End A D) (g * f)) :=
    IsLocalizedModule.Away.isUnit_algebraMap b (g * f)
  have hgD : IsUnit (algebraMap A (Module.End A D) g) := by
    rw [map_mul] at hgfD
    exact ((Commute.map (Commute.all g f) (algebraMap A (Module.End A D))).isUnit_mul_iff.mp
      hgfD).1
  have hC (n : ℕ) : Function.Bijective (fun x : C => g ^ n • x) := by
    have hh : IsUnit (algebraMap A (Module.End A C) (g ^ n)) := by
      simpa only [map_pow] using hgC.pow n
    exact (Module.End.isUnit_iff _).mp hh
  have hD (n : ℕ) : Function.Injective (fun x : D => g ^ n • x) := by
    have hh : IsUnit (algebraMap A (Module.End A D) (g ^ n)) := by
      simpa only [map_pow] using hgD.pow n
    exact ((Module.End.isUnit_iff _).mp hh).1
  constructor
  · intro y
    obtain ⟨n, x, hx⟩ := IsLocalizedModule.Away.surj b (g * f) y
    obtain ⟨z, hz⟩ := (hC n).2 (a x)
    refine ⟨n, z, hD n ?_⟩
    calc
      g ^ n • r z = r (g ^ n • z) := (r.map_smul _ _).symm
      _ = r (a x) := congrArg r hz
      _ = b x := LinearMap.congr_fun comm x
      _ = (g * f) ^ n • y := hx.symm
      _ = g ^ n • (f ^ n • y) := by rw [mul_pow, mul_smul]
  · intro x hx
    obtain ⟨n, z, hz⟩ := IsLocalizedModule.Away.surj a g x
    have hbz : b z = 0 := by
      rw [← LinearMap.congr_fun comm z, LinearMap.comp_apply, ← hz, map_smul, hx, smul_zero]
    obtain ⟨k, hk⟩ := IsLocalizedModule.Away.exists_of_eq (g * f)
      (show b z = b 0 by simpa only [map_zero] using hbz)
    have hkill : (g * f) ^ k • (g ^ n • x) = 0 := by
      rw [hz, ← a.map_smul, hk, smul_zero, map_zero]
    refine ⟨k, (hC (n + k)).1 ?_⟩
    change g ^ (n + k) • (f ^ k • x) = g ^ (n + k) • (0 : C)
    rw [smul_zero]
    calc
      g ^ (n + k) • (f ^ k • x) = (g * f) ^ k • (g ^ n • x) := by
        simp only [smul_smul]
        congr 1
        rw [pow_add, mul_pow]
        ring
      _ = 0 := hkill

end Localization

section Tilde

variable {R : CommRingCat.{u}} (M : ModuleCat.{u} R)

/-- Mathlib's actual tilde sheaf with its original structural coefficient action. -/
abbrev tildeModuleSheaf : TopCat.Sheaf (ModuleCat R) (Spec R) :=
  modulesSpecToSheaf.obj (tilde M)

/-- The original tilde sheaf, forgetting only its coefficient action. -/
abbrev tildeAbSheaf : TopCat.Sheaf AddCommGrpCat.{u} (Spec R) :=
  (sheafCompose (Opens.grothendieckTopology (Spec R))
    (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).obj (tildeModuleSheaf M)

/-- Actual sections of the tilde module sheaf on the specified open. -/
abbrev sections (U : (Spec R).Opens) := (tildeModuleSheaf M).obj.obj (op U)

/-- The original restriction, linear for the original coefficient action. -/
def res {U V : (Spec R).Opens} (hVU : V ≤ U) : sections M U →ₗ[R] sections M V :=
  ((tildeModuleSheaf M).obj.map (homOfLE hVU).op).hom

@[simp] theorem res_refl (U : (Spec R).Opens) : res M (le_refl U) = LinearMap.id := by
  ext x
  exact congrArg (fun k : sections M U ⟶ sections M U => k x)
    ((tildeModuleSheaf M).obj.map_id (op U))

@[simp] theorem res_res {U V W : (Spec R).Opens} (hWV : W ≤ V) (hVU : V ≤ U)
    (x : sections M U) : res M hWV (res M hVU x) = res M (hWV.trans hVU) x := by
  change ((tildeModuleSheaf M).obj.map (homOfLE hVU).op ≫
    (tildeModuleSheaf M).obj.map (homOfLE hWV).op) x = _
  rw [← CategoryTheory.Functor.map_comp]
  rfl

/-- The actual global-module-to-principal-open map. -/
def toBasic (g : R) : M →ₗ[R] sections M (PrimeSpectrum.basicOpen g) :=
  (tilde.toOpen M (PrimeSpectrum.basicOpen g)).hom

instance (g : R) : IsLocalizedModule.Away g (toBasic M g) := by
  dsimp [toBasic]
  infer_instance

/-- Restricting the actual localization map gives the actual localization map. -/
theorem res_toBasic (g f : R) (x : M) :
    res M (PrimeSpectrum.basicOpen_mul_le_left g f) (toBasic M g x) =
      toBasic M (g * f) x := by
  exact congrArg (fun k : M ⟶ sections M (PrimeSpectrum.basicOpen (g * f)) => k x)
    (tilde.toOpen_res M _ _ (homOfLE (PrimeSpectrum.basicOpen_mul_le_left g f)))

/-- The original principal-open restriction clears denominators and kills its kernel
by a power of the original coefficient, with no new module/sheaf model. -/
theorem principal_restriction_conditions (g f : R) :
    (∀ y : sections M (PrimeSpectrum.basicOpen (g * f)),
      ∃ (n : ℕ) (x : sections M (PrimeSpectrum.basicOpen g)),
        res M (PrimeSpectrum.basicOpen_mul_le_left g f) x = f ^ n • y) ∧
    (∀ x : sections M (PrimeSpectrum.basicOpen g),
      res M (PrimeSpectrum.basicOpen_mul_le_left g f) x = 0 →
        ∃ n : ℕ, f ^ n • x = 0) := by
  apply away_restriction_conditions g f (toBasic M g) (toBasic M (g * f))
    (res M (PrimeSpectrum.basicOpen_mul_le_left g f))
  exact LinearMap.ext (res_toBasic M g f)

end Tilde

end WP.AlgebraicGeometry.AffineH1
