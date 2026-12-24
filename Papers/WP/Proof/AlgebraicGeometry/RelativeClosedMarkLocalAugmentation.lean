import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.Algebra
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! The original affine augmentation localized at the actual closed marking point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

namespace WP.AlgebraicGeometry

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
  (ε : A →ₐ[R] R) (m : Ideal R) [m.IsPrime]

/-- The point of the actual original marked curve above the given base prime. -/
abbrev relativeClosedMarkPrime : Ideal A := m.comap ε.toRingHom

private abbrev P := relativeClosedMarkPrime ε m
private abbrev Rm := Localization.AtPrime m
private abbrev Ap := Localization.AtPrime (P ε m)

omit [m.IsPrime] in
private theorem relativeClosedMarkPrime_under : m = (P ε m).comap (algebraMap R A) := by
  ext x
  change x ∈ m ↔ ε (algebraMap R A x) ∈ m
  rw [ε.commutes]
  rfl

/-- Localization preserves the original relative coefficient map at the actual
marking prime. -/
abbrev relativeClosedMarkLocalAlgebra : Algebra (Rm m) (Ap ε m) :=
  (Localization.localRingHom m (P ε m) (algebraMap R A) (relativeClosedMarkPrime_under ε m)).toAlgebra

/-- The actual marked evaluation on the local curve ring is the ordinary
localization of the original evaluation. -/
def relativeClosedMarkLocalAugmentation :
    letI := relativeClosedMarkLocalAlgebra ε m
    Ap ε m →ₐ[Rm m] Rm m := by
  let I := P ε m
  letI := relativeClosedMarkLocalAlgebra ε m
  let f := Localization.localRingHom I m ε.toRingHom rfl
  let g := Localization.localRingHom m I (algebraMap R A) (relativeClosedMarkPrime_under ε m)
  have h : f.comp g = RingHom.id (Rm m) := by
    apply IsLocalization.ringHom_ext m.primeCompl
    apply RingHom.ext
    intro x
    change f (g (algebraMap R (Rm m) x)) = algebraMap R (Rm m) x
    rw [Localization.localRingHom_to_map, Localization.localRingHom_to_map]
    exact congrArg (algebraMap R (Rm m)) (ε.commutes x)
  exact { f with commutes' := fun x => congrArg (fun j : Rm m →+* Rm m => j x) h }

/-- The original marking ideal extends to the exact kernel of the localized augmentation. -/
theorem relativeClosedMarkLocalAugmentation_ker :
    letI := relativeClosedMarkLocalAlgebra ε m
    RingHom.ker (relativeClosedMarkLocalAugmentation ε m).toRingHom =
      (RingHom.ker ε.toRingHom).map (algebraMap A (Ap ε m)) := by
  let := relativeClosedMarkLocalAlgebra ε m
  let I := P ε m
  have hm : I.primeCompl.map ε.toRingHom = m.primeCompl := by
    ext x
    change (∃ a, a ∉ I ∧ ε a = x) ↔ x ∉ m
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ha
    · intro hx
      exact ⟨algebraMap R A x, by change ε (algebraMap R A x) ∉ m; rw [ε.commutes]; exact hx,
        ε.commutes x⟩
  exact IsLocalization.ker_map (S := Ap ε m) (Rm m) ε.toRingHom hm

/-- Flatness over the original base gives flatness at the same original marked
local rings. -/
theorem relativeClosedMarkLocalAlgebra_flat [Module.Flat R A] :
    letI := relativeClosedMarkLocalAlgebra ε m
    Module.Flat (Rm m) (Ap ε m) :=
  ((RingHom.flat_algebraMap_iff (R := R) (S := A)).mpr inferInstance).localRingHom
    (P ε m) m (relativeClosedMarkPrime_under ε m)

end WP.AlgebraicGeometry
