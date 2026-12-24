import Papers.WP.Proof.AlgebraicGeometry.ActualPencilProjectiveChange

/-! Literal fibres of the fixed proper flat pencil family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

open Table MvPolynomial

variable {m r : ℕ} {R : Type} [CommRing R] [Algebra ℂ R]
    {S : Type} [CommRing S] [Algebra ℂ S]
    {p : Coord (weight m r) none →ₐ[ℂ] R}
    {q : Coord (weight m r) none →ₐ[ℂ] S}
    [Algebra R S] (hf : ∀ i, algebraMap R S (p i) = q i)

attribute [local instance] standardGrading
namespace Transport

open scoped TensorProduct
local notation "f" => algebraMap R S

def baseChange : curve q ⟶ curve p :=
  (projIso hf).inv ≫ gradedProjScalarChange (S := S) (grade p)

theorem cartesian : IsPullback (baseChange hf) (ground q) (ground p) (Spec.algebraMap R S) := by
  refine (gradedProjScalarChange_isPullback_allDegrees (S := S) (grade p)).of_iso
    (projIso hf) (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp [ground]) (by simp)
  · simp [baseChange]
  · simpa only [Iso.refl_hom, Category.comp_id] using (projIso_over hf).symm

end Transport

abbrev param (m r : ℕ) := Coord (weight m r) none

abbrev universalParameter (m r : ℕ) := AlgHom.id ℂ (param m r)

def family (m r : ℕ) := ground (universalParameter m r)

theorem family_flat (m r : ℕ) : Flat (family m r) := ground_flat _

theorem family_proper (m r : ℕ) : IsProper (family m r) := ground_proper _

theorem param_finiteType (m r : ℕ) : Algebra.FiniteType ℂ (param m r) := Table.finiteType _ _

theorem actual_fibre (m r : ℕ) (t : param m r →ₐ[ℂ] R) :
    ∃ a : curve t ⟶ curve (universalParameter m r),
      IsPullback a (ground t) (family m r) (Spec.map (CommRingCat.ofHom t.toRingHom)) := by
  let _ : Algebra (param m r) R := t.toRingHom.toAlgebra
  exact ⟨_, Transport.cartesian (p := universalParameter m r) (q := t) fun _ => rfl⟩

theorem exists_stableFibre {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of ℂ)) g n)
    (hr : 2 < 2 * g + n) :
    ∃ (m r : ℕ) (t : param m r →ₐ[ℂ] ℂ) (a : F.prestable.curve ⟶ curve (universalParameter m r)),
      IsPullback a F.prestable.projection (family m r)
        (Spec.map (CommRingCat.ofHom t.toRingHom)) := by
  obtain ⟨m,r,t,b,hb⟩ := exists_parameterProj F hr
  obtain ⟨a,ha⟩ := actual_fibre m r t
  refine ⟨m,r,t,b.hom ≫ a,ha.of_iso b.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp) ?_ (by simp) (by simp)⟩
  rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, ← hb, Iso.inv_hom_id_assoc]


end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
