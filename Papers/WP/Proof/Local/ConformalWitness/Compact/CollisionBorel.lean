import Papers.WP.Proof.Local.ConformalWitness.Compact.TranslateCutoff
import Papers.WP.Proof.Local.AxisIntersection.Intersection

/-! Borel recognition of actual compact-patch projection injectivity in the
original quotient, through the same finite FULL displacement window. -/

noncomputable section

open Set MeasureTheory Topology
open scoped UpperHalfPlane

namespace WP.V5.Local.ConformalWitness.Compact

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WindowGroup
open WP.V5.Local.Factorial WP.V5.Local.ConformalWitness WP.V5.Local.AxisIntersection

theorem isClosed_collides {K : Set ℍ} (hK : IsCompact K) :
    IsClosed {g : PSL2 | collides K g} := by
  let T : Set (PSL2 × (ℍ × ℍ)) := {p | p.1 • p.2.1 = p.2.2}
  have hT : IsClosed T := isClosed_eq (by fun_prop) (by fun_prop)
  have h := isClosed_exists_mem_compact T hT (K ×ˢ K) (hK.prod hK)
  convert h using 1
  ext g
  constructor
  · rintro ⟨z, hz, hgz⟩
    exact ⟨(z, g • z), ⟨hz, hgz⟩, rfl⟩
  · rintro ⟨p, hp, he⟩
    exact ⟨p.1, hp.1, he.symm ▸ hp.2⟩

/-- This finite tuple event encodes a nonidentity collision of the actual
compact patch; no supplied Borel predicate or enumeration is an input. -/
def collisionAtoms (K : Set ℍ) : Set (Fin 1 → PSL2) :=
  {a | a 0 ≠ 1 ∧ collides K (a 0)}

theorem measurableSet_collisionAtoms {K : Set ℍ} (hK : IsCompact K) :
    MeasurableSet (collisionAtoms K) := by
  have he : collisionAtoms K =
      (fun a : Fin 1 → PSL2 => a 0) ⁻¹' ({g : PSL2 | g ≠ 1} ∩ {g | collides K g}) := by
    rfl
  rw [he]
  exact (((measurableSet_singleton (1 : PSL2)).compl).inter
    (isClosed_collides hK).measurableSet).preimage (measurable_pi_apply 0)

theorem projection_injOn_iff_not_hasTuple (Gamma : SurfaceGroup) {K : Set ℍ} (n : ℕ)
    (hK : K ⊆ Metric.closedBall UpperHalfPlane.I (n : ℝ)) :
    InjOn (projection Gamma) K ↔
      ¬hasTuple 1 (collisionAtoms K) (actualFullWindow Gamma (2 * n)) := by
  rw [projection_injOn_iff_no_window_collision Gamma n hK]
  constructor
  · intro hn
    rintro ⟨a, ha, hne, hc⟩
    exact hn (a 0) (ha 0) hne hc
  · intro hn g hg hne hc
    apply hn
    exact ⟨fun _ => g, fun _ => hg, hne, hc⟩

/-- A genuine Borel geometric property of the SAME orbit projection. -/
theorem measurableSet_projection_injOn {K : Set ℍ} (hK : IsCompact K) (n : ℕ)
    (hbound : K ⊆ Metric.closedBall UpperHalfPlane.I (n : ℝ)) :
    MeasurableSet {Gamma : SurfaceGroup | InjOn (projection Gamma) K} := by
  have he : {Gamma : SurfaceGroup | InjOn (projection Gamma) K} =
      (fun Gamma => actualFullWindow Gamma (2 * n)) ⁻¹'
        {q | ¬hasTuple 1 (collisionAtoms K) q} := by
    ext Gamma
    exact projection_injOn_iff_not_hasTuple Gamma n hbound
  rw [he]
  exact (measurableSet_hasTuple 1 (collisionAtoms K)
    (measurableSet_collisionAtoms hK)).compl.preimage (measurable_actual_full_window (2 * n))

/-- Concrete thickness instance: the actual closed root ball is tested in
one explicit finite full group window; no injectivity-radius field is used. -/
theorem measurableSet_projection_injOn_closedBall (n : ℕ) :
    MeasurableSet {Gamma : SurfaceGroup |
      InjOn (projection Gamma) (Metric.closedBall UpperHalfPlane.I (n : ℝ))} :=
  measurableSet_projection_injOn (isCompact_closedBall _ _) n subset_rfl

end WP.V5.Local.ConformalWitness.Compact
