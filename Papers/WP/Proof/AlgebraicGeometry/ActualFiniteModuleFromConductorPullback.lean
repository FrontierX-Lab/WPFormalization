import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.RingTheory.RingHom.Finite

/-! Finiteness of the original affine normalized coefficient ring over
its conductor pullback follows from finiteness on the conductor. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

set_option maxHeartbeats 1050000 in
-- Lift finite generators on the conductor and a correction in the actual kernel.
/-- For a genuine square of section rings, surjectivity to the
normalized conductor and finiteness over the singular ring give
finiteness of the original normalization over its original pullback. -/
theorem actualConductorPullback_finite_normalizedRing
    {R A B C : CommRingCat.{0}} (u : R ⟶ A) (v : R ⟶ B) (a : A ⟶ C) (b : B ⟶ C)
    (H : IsPullback u v a b) (ha : Function.Surjective a) (hb : b.hom.Finite) :
    u.hom.Finite := by
  classical
  let h := H.map (forget CommRingCat)
  have hv : Function.Surjective v := by
    intro y
    obtain ⟨x, hx⟩ := ha (b y)
    obtain ⟨r, _, hr⟩ := Types.exists_of_isPullback h x y hx
    exact ⟨r, hr⟩
  let _ : Algebra R A := u.hom.toAlgebra
  let _ : Algebra R B := v.hom.toAlgebra
  let _ : Algebra B C := b.hom.toAlgebra
  let _ : Algebra A C := a.hom.toAlgebra
  let _ : Algebra R C := (v ≫ b).hom.toAlgebra
  let _ : IsScalarTower R B C := IsScalarTower.of_algebraMap_eq' rfl
  let _ : IsScalarTower R A C := IsScalarTower.of_algebraMap_eq'
    (congrArg CommRingCat.Hom.hom H.w.symm)
  let _ : Module.Finite R B := Module.Finite.of_surjective (Algebra.linearMap R B) hv
  let _ : Module.Finite B C := hb
  let _ : Module.Finite R C := Module.Finite.trans B C
  obtain ⟨S, hS⟩ := (Module.Finite.fg_top (R := R) (M := C))
  let c (x : S) := Classical.choose (ha x.val)
  have hc (x : S) : a (c x) = x.val := Classical.choose_spec (ha x.val)
  let T : Finset A := insert 1 (S.attach.image c)
  let E := Submodule.span R (T : Set A)
  let m : A →ₗ[R] C := (Algebra.linearMap A C).restrictScalars R
  have hE : E.map m = ⊤ := by
    apply top_unique
    rw [← hS]
    apply Submodule.span_le.mpr
    intro x hx
    refine ⟨c ⟨x, hx⟩, Submodule.subset_span ?_, hc ⟨x, hx⟩⟩
    change c ⟨x, hx⟩ ∈ T
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem c (Finset.mem_attach _ _))
  have hTop : E = ⊤ := by
    apply top_unique
    intro x _
    have hx : m x ∈ E.map m := hE.symm ▸ Submodule.mem_top
    obtain ⟨z, hz, hzx⟩ := hx
    have hz₀ : a (x - z) = b (0 : B) := by
      change a z = a x at hzx
      rw [map_sub, map_zero, hzx, sub_self]
    obtain ⟨r, hr, _⟩ := Types.exists_of_isPullback h (x - z) 0 hz₀
    have h1 : (1 : A) ∈ E := Submodule.subset_span (Finset.mem_insert_self _ _)
    have hrE : x - z ∈ E := by
      have hR : r • (1 : A) = x - z := by
        rw [Algebra.smul_def, mul_one]
        exact hr
      exact hR ▸ E.smul_mem r h1
    simpa only [sub_add_cancel] using E.add_mem hrE hz
  exact ⟨⟨T, hTop⟩⟩

end WP.AlgebraicGeometry.MarkedCurves
