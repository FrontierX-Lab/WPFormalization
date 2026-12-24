import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeAffineClosedFibreScheme
import Papers.WP.Proof.AlgebraicGeometry.RelativeClosedMarkLocalAugmentation

/-! The original marking augmentation on the actual closed affine fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (ε : A →ₐ[R] R) (m : Ideal R)

private abbrev J := m.map (algebraMap R A)
private abbrev K := R ⧸ m
private abbrev F := A ⧸ J (A := A) m
private abbrev I := RingHom.ker ε.toRingHom
private abbrev π := Ideal.Quotient.mk (J (A := A) m)

private theorem fibreEvaluation_le_comap : J (A := A) m ≤ m.comap ε.toRingHom := by
  rw [Ideal.map_le_iff_le_comap]
  intro r hr
  change ε (algebraMap R A r) ∈ m
  rwa [ε.commutes]

/-- The original augmentation on the ring of the actual affine closed fibre,
with scalar ring the actual quotient of the original coefficient base. -/
def relativeClosedMarkFibreAugmentation : F (A := A) m →ₐ[K m] K m :=
  { Ideal.quotientMap m ε.toRingHom (fibreEvaluation_le_comap ε m) with
    commutes' x := by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      change Ideal.Quotient.mk m (ε (algebraMap R A r)) = Ideal.Quotient.mk m r
      rw [ε.commutes]
      rfl }

/-- The fibre evaluation reads the actual quotient of each original marking value. -/
theorem relativeClosedMarkFibreAugmentation_mk (a : A) :
    relativeClosedMarkFibreAugmentation ε m (π m a) = Ideal.Quotient.mk m (ε a) := rfl

/-- The original mark's defining ideal becomes its true extended ideal in the fibre. -/
theorem relativeClosedMarkFibreAugmentation_ker :
    RingHom.ker (relativeClosedMarkFibreAugmentation ε m).toRingHom = (I ε).map (π m) := by
  let q := relativeClosedMarkFibreAugmentation ε m
  apply le_antisymm
  · intro z hz
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    let b := a - algebraMap R A (ε a)
    have hb : b ∈ I ε := by
      change ε (a - algebraMap R A (ε a)) = 0
      rw [map_sub, ε.commutes]
      exact sub_self _
    have ha : ε a ∈ m := Ideal.Quotient.eq_zero_iff_mem.mp (show Ideal.Quotient.mk m (ε a) = 0 from hz)
    have hab : π m b = π m a := by
      change π m (a - algebraMap R A (ε a)) = π m a
      rw [map_sub, (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem (algebraMap R A) ha)), sub_zero]
    rw [← hab]
    exact Ideal.mem_map_of_mem _ hb
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    change Ideal.Quotient.mk m (ε a) = 0
    rw [show ε a = 0 from ha, map_zero]

/-- Its marked point lies over the original actual augmentation point on the curve. -/
theorem relativeClosedMarkFibreAugmentation_ker_comap :
    (RingHom.ker (relativeClosedMarkFibreAugmentation ε m).toRingHom).comap (π m) =
      relativeClosedMarkPrime ε m := by
  ext x
  change Ideal.Quotient.mk m (ε x) = 0 ↔ ε x ∈ m
  exact Ideal.Quotient.eq_zero_iff_mem

end WP.AlgebraicGeometry
