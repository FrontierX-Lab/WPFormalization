import Papers.WP.Proof.AlgebraicGeometry.ActualFinitePencilLinearPresentation
import Mathlib.LinearAlgebra.Isomorphisms

/-! Descent of linear and bilinear operations through a pencil presentation.
Both conditions are tested on the lower twist over the ground ring. -/

noncomputable section
set_option autoImplicit false

open Polynomial TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R W V M N : Type} [CommRing R] [AddCommGroup W] [Module R W]
    [AddCommGroup V] [Module R V] [AddCommGroup M] [Module R M]
    [Module R[X] M] [IsScalarTower R R[X] M]
    [AddCommGroup N] [Module R N] [Module R[X] N] [IsScalarTower R R[X] N]
    (s t : W →ₗ[R] V) (f : V →ₗ[R] M)
    (he : LinearMap.range (actualPencilRelation s t) = LinearMap.ker (f.liftBaseChange R[X]))
    (hg : Function.Surjective (f.liftBaseChange R[X]))

include hg
omit [Module R N] [IsScalarTower R R[X] N] in
/-- Equality on the original sections detects equality on the full chart. -/
theorem actualPencilChartMap_ext {a b : M →ₗ[R[X]] N} (h : ∀ v, a (f v) = b (f v)) :
    a = b := by
  apply LinearMap.ext
  intro m
  obtain ⟨z, rfl⟩ := hg m
  induction z using TensorProduct.inductionOn with
  | tmul p v => rw [LinearMap.liftBaseChange_tmul, map_smul, map_smul, h]
  | add _ _ ha hb => rw [map_add, map_add, map_add, ha, hb]

omit hg

include he hg in
/-- A ground-linear assignment on the high twist gives a unique map on
the affine chart exactly when it respects the linear pencil. -/
theorem actualPencilChartMap_iff (a : V →ₗ[R] N) :
    (∃! b : M →ₗ[R[X]] N, ∀ v, b (f v) = a v) ↔
      ∀ w, a (t w) = (X : R[X]) • a (s w) := by
  let F := f.liftBaseChange R[X]
  have kerTest (b : V →ₗ[R] N) :
      LinearMap.ker F ≤ LinearMap.ker (b.liftBaseChange R[X]) ↔
        ∀ w, b (t w) = (X : R[X]) • b (s w) := by
    rw [show LinearMap.ker F = _ from he.symm]
    have eq (p : R[X]) (w : W) :
        b.liftBaseChange R[X] (actualPencilRelation s t (p ⊗ₜ[R] w)) =
          p • ((X : R[X]) • b (s w) - b (t w)) := by
      change b.liftBaseChange R[X] (p •
        ((X : R[X]) ⊗ₜ[R] s w - (1 : R[X]) ⊗ₜ[R] t w)) = _
      rw [map_smul, map_sub, LinearMap.liftBaseChange_tmul, LinearMap.liftBaseChange_one_tmul]
    constructor
    · intro h w
      have k := LinearMap.mem_ker.mp (h ⟨(1 : R[X]) ⊗ₜ[R] w, rfl⟩)
      rw [eq, one_smul] at k
      exact (sub_eq_zero.mp k).symm
    · rintro h _ ⟨z, rfl⟩
      rw [LinearMap.mem_ker]
      induction z using TensorProduct.inductionOn with
      | tmul p w => rw [eq, h, sub_self, smul_zero]
      | add _ _ ha hb => rw [map_add, map_add, ha, hb, add_zero]
  constructor
  · rintro ⟨b, hb, _⟩ w
    have h := LinearMap.mem_ker.mp (show actualPencilRelation s t
        ((1 : R[X]) ⊗ₜ[R] w) ∈ LinearMap.ker F from by
      rw [show LinearMap.ker F = _ from he.symm]
      exact ⟨_, rfl⟩)
    change F ((1 : R[X]) • ((X : R[X]) ⊗ₜ[R] s w - (1 : R[X]) ⊗ₜ[R] t w)) = 0 at h
    rw [one_smul, map_sub, LinearMap.liftBaseChange_tmul, LinearMap.liftBaseChange_one_tmul,
      sub_eq_zero] at h
    have k : f (t w) = (X : R[X]) • f (s w) := h.symm
    rw [← hb, ← hb, k, map_smul]
  · intro h
    let a' := (LinearMap.ker F).liftQ (a.liftBaseChange R[X]) ((kerTest a).mpr h)
    let b := a'.comp (F.quotKerEquivOfSurjective hg).symm.toLinearMap
    have hb (v : V) : b (f v) = a v := by
      have k : f v = F ((1 : R[X]) ⊗ₜ[R] v) :=
        (LinearMap.liftBaseChange_one_tmul R[X] f v).symm
      rw [k]
      change a' ((F.quotKerEquivOfSurjective hg).symm (F _)) = _
      rw [LinearMap.quotKerEquivOfSurjective_symm_apply]
      exact LinearMap.liftBaseChange_one_tmul R[X] a v
    exact ⟨b, hb, fun c hc => actualPencilChartMap_ext f hg fun v => (hc v).trans (hb v).symm⟩

include he hg in
/-- The two pencil equations suffice for a bilinear operation on chart sections. -/
theorem existsUnique_actualPencilChartBilinearMap (a : V →ₗ[R] V →ₗ[R] N)
    (hl : ∀ w v, a (t w) v = (X : R[X]) • a (s w) v)
    (hr : ∀ v w, a v (t w) = (X : R[X]) • a v (s w)) :
    ∃! b : M →ₗ[R[X]] M →ₗ[R[X]] N, ∀ v u, b (f v) (f u) = a v u := by
  choose g hg' using fun v => ((actualPencilChartMap_iff s t f he hg (a v)).mpr (hr v)).exists
  let G : V →ₗ[R] M →ₗ[R[X]] N := {
    toFun := g
    map_add' := fun v u => actualPencilChartMap_ext f hg fun z => by
      rw [LinearMap.add_apply, hg', hg', hg', map_add, LinearMap.add_apply]
    map_smul' := fun r v => actualPencilChartMap_ext f hg fun z => by
      simp only [RingHom.id_apply, LinearMap.smul_apply, hg', map_smul] }
  have hG (v u : V) : G v (f u) = a v u := hg' v u
  have hX (w : W) : G (t w) = (X : R[X]) • G (s w) := by
    apply actualPencilChartMap_ext f hg
    intro u
    rw [LinearMap.smul_apply, hG, hG, hl]
  obtain ⟨b, hb, _⟩ := (actualPencilChartMap_iff s t f he hg G).mpr hX
  have h (v u : V) : b (f v) (f u) = a v u := by rw [hb, hG]
  refine ⟨b, h, fun c hc => actualPencilChartMap_ext f hg fun v => ?_⟩
  exact actualPencilChartMap_ext f hg fun u => (hc v u).trans (h v u).symm

end WP.AlgebraicGeometry.MarkedCurves
