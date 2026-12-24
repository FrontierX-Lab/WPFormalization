import Papers.WP.Proof.Local.BallBorel.WindowFiniteness
import Papers.WP.Proof.Local.Joint.RootedWPLaw

/-! Literal frame-conjugated actual PSL groups and primitive configurations.
Finiteness is proved for each actual discrete group; no sampled configuration,
replacement group, expectation, or statistical identity is a field. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory Topology
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.TupleIntegral
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BallBorel
open WP.V5.Local.Factorial

abbrev frameDeck (Gamma : SurfaceGroup) (h : PSL2) : Subgroup PSL2 :=
  (frameConjugate h Gamma.val).group

def frameInto (Gamma : SurfaceGroup) (h : PSL2) : frameDeck Gamma h →* Gamma.val.group :=
  (MulAut.conj h).toMonoidHom.subgroupComap Gamma.val.group

theorem frameInto_injective (Gamma : SurfaceGroup) (h : PSL2) :
    Function.Injective (frameInto Gamma h) :=
  MonoidHom.subgroupComap_injective _ _ (MulAut.conj h).injective

theorem continuous_frameInto (Gamma : SurfaceGroup) (h : PSL2) :
    Continuous (frameInto Gamma h) := by
  exact ((IsTopologicalGroup.continuous_conj h).comp continuous_subtype_val).subtype_mk _

instance frameDeck_discrete (Gamma : SurfaceGroup) (h : PSL2) :
    DiscreteTopology (frameDeck Gamma h) :=
  DiscreteTopology.of_continuous_injective (continuous_frameInto Gamma h)
    (frameInto_injective Gamma h)

theorem frameDeck_torsionFree (Gamma : SurfaceGroup) (h : PSL2) :
    TorsionFree (frameDeck Gamma h) := by
  intro a m hm hp
  apply frameInto_injective Gamma h
  have hpow : (frameInto Gamma h a) ^ m = 1 := by
    rw [← map_pow, hp, map_one]
  simpa only [map_one] using Gamma.property.2 (frameInto Gamma h a) m hm hpow

def reframedSurface (Gamma : SurfaceGroup) (h : PSL2) : SurfaceGroup :=
  ⟨frameConjugate h Gamma.val, inferInstance, frameDeck_torsionFree Gamma h⟩

@[simp] theorem mem_reframedSurface (Gamma : SurfaceGroup) (h a : PSL2) :
    a ∈ (reframedSurface Gamma h).val.group ↔ h * a * h⁻¹ ∈ Gamma.val.group := Iff.rfl

/-- Actual finite primitive configuration; the finiteness proof is a theorem
about this literal subgroup, not an admitted existential choice. -/
def primitiveConfigurationExact (Gamma : SurfaceGroup) (R : ℝ) : Configuration PSL2 :=
  primitiveConfiguration Gamma R (finite_primitiveWindow Gamma.val.group R)

@[simp] theorem mem_primitiveConfigurationExact (Gamma : SurfaceGroup) (R : ℝ) (a : PSL2) :
    a ∈ (primitiveConfigurationExact Gamma R).atoms ↔ a ∈ primitiveWindow Gamma.val.group R := by
  exact (finite_primitiveWindow Gamma.val.group R).mem_toFinset

def framedConfiguration (Gamma : SurfaceGroup) (R : ℝ) (h : PSL2) : Configuration PSL2 :=
  primitiveConfigurationExact (reframedSurface Gamma h) R

/-- Deck-left multiplication changes the representative frame, not its read group. -/
theorem reframedSurface_deck_mul (Gamma : SurfaceGroup) (a : Deck Gamma) (h : PSL2) :
    reframedSurface Gamma ((a : PSL2) * h) = reframedSurface Gamma h := by
  apply Subtype.ext
  apply congrArg SubgroupState.mk
  ext b
  change (((a : PSL2) * h) * b * ((a : PSL2) * h)⁻¹ ∈ Gamma.val.group) ↔
    h * b * h⁻¹ ∈ Gamma.val.group
  have he : ((a : PSL2) * h) * b * ((a : PSL2) * h)⁻¹ =
      (a : PSL2) * (h * b * h⁻¹) * (a : PSL2)⁻¹ := by group
  rw [he]
  constructor
  · intro hb
    have hh := Gamma.val.group.mul_mem
      (Gamma.val.group.mul_mem (Gamma.val.group.inv_mem a.property) hb) a.property
    have he' : (a : PSL2)⁻¹ * ((a : PSL2) * (h * b * h⁻¹) * (a : PSL2)⁻¹) *
        (a : PSL2) = h * b * h⁻¹ := by group
    rwa [he'] at hh
  · intro hb
    exact Gamma.val.group.mul_mem (Gamma.val.group.mul_mem a.property hb)
      (Gamma.val.group.inv_mem a.property)

/-- The actual primitive configuration descends to the genuine frame quotient. -/
def frameConfiguration (Gamma : SurfaceGroup) (R : ℝ) : FrameBundle Gamma → Configuration PSL2 :=
  Quotient.lift (framedConfiguration Gamma R) (by
    intro h k hhk
    obtain ⟨a, rfl⟩ := MulAction.mem_orbit_iff.mp hhk
    change primitiveConfigurationExact (reframedSurface Gamma ((a : PSL2) * k)) R = _
    rw [reframedSurface_deck_mul]
    rfl)

@[simp] theorem frameConfiguration_projection (Gamma : SurfaceGroup) (R : ℝ) (h : PSL2) :
    frameConfiguration Gamma R (frameProjection Gamma h) = framedConfiguration Gamma R h := rfl

end WP.V5.Local.TupleIntegral
