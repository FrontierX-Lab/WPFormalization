import Papers.WP.Proof.Topology.PeriodicPath.PeriodicPathProjection

noncomputable section
open Set

namespace WP.Topology.PeriodicPathLift

variable {X Y : Type*} [TopologicalSpace X]

/-- Original half-open simplicity downstairs and the absence of nonzero
periods upstairs imply injectivity of the whole real lift. In particular no
embedding of the extended lift is assumed. -/
theorem periodicExtension_injective (T : X ≃ₜ X) (F : C(unitInterval, X))
    (hF : F 1 = T (F 0)) (q : X → Y) (hq : ∀ x, q (T x) = q x)
    (hbase : InjOn (fun t : unitInterval => q (F t)) (Ico (0 : unitInterval) 1))
    (hfree : ∀ n : ℤ, n ≠ 0 → ∀ x : X, (T ^ n) x ≠ x) :
    Function.Injective (periodicExtension T F hF) := by
  intro s t he
  have hproj := congrArg q he
  rw [periodicExtension_projection T F hF q hq,
    periodicExtension_projection T F hF q hq] at hproj
  have hfrac : fractionParameter s = fractionParameter t :=
    hbase (fractionParameter_mem_Ico s) (fractionParameter_mem_Ico t) hproj
  rw [periodicExtension_formula, periodicExtension_formula, hfrac] at he
  have hperiod : (T ^ (Int.floor s - Int.floor t)) (F (fractionParameter t)) =
      F (fractionParameter t) := by
    apply (T ^ Int.floor t).injective
    rw [← Homeomorph.mul_apply, ← zpow_add]
    have hexp : Int.floor t + (Int.floor s - Int.floor t) = Int.floor s := by omega
    rw [hexp]
    exact he
  have hfloor : Int.floor s = Int.floor t := by
    by_contra hne
    exact hfree _ (sub_ne_zero.mpr hne) _ hperiod
  calc
    s = (Int.floor s : ℝ) + Int.fract s := (Int.floor_add_fract s).symm
    _ = (Int.floor t : ℝ) + Int.fract t := by
      rw [hfloor, show Int.fract s = Int.fract t from congrArg Subtype.val hfrac]
    _ = t := Int.floor_add_fract t

/-- Bundled existence for geometry consumers. Its hypotheses speak only
about the original segment and actual deck action; the continuous, injective,
equivariant full real line is the conclusion. -/
theorem exists_injective_periodicExtension (T : X ≃ₜ X) (F : C(unitInterval, X))
    (hF : F 1 = T (F 0)) (q : X → Y) (hq : ∀ x, q (T x) = q x)
    (hbase : InjOn (fun t : unitInterval => q (F t)) (Ico (0 : unitInterval) 1))
    (hfree : ∀ n : ℤ, n ≠ 0 → ∀ x : X, (T ^ n) x ≠ x) :
    ∃ G : C(ℝ, X), Function.Injective G ∧
      (∀ t : unitInterval, G t.val = F t) ∧
      (∀ t : ℝ, G (t + 1) = T (G t)) ∧
      (∀ t : ℝ, q (G t) = q (F (fractionParameter t))) :=
  ⟨periodicExtension T F hF, periodicExtension_injective T F hF q hq hbase hfree,
    periodicExtension_on_unit T F hF, periodicExtension_add_one T F hF,
    periodicExtension_projection T F hF q hq⟩

end WP.Topology.PeriodicPathLift
