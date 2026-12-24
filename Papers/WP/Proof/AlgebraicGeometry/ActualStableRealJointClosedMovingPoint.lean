import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointClosedMeasured

/-! The actual closed marked family has the required moving-point area. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter
open scoped Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Pieces WP.External WP.V5.GenuineChildCut MeasureTheory

open Polynomial Leading

namespace ClosedFibre

open Set
open WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.MarkedReference
open WP.V5.Local.Statements WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.Geometry.HyperbolicModel CompleteFiniteType FiniteCut ConvexDomain
open scoped UpperHalfPlane MatrixGroups ENNReal

variable {g : ℕ} (h : WP.Stable g 0)

def surface (h : WP.Stable g 0) : Fixed := ⟨g,0,h,0,fun _ => le_rfl⟩

def representative (q : (surface h).Q) : (surface h).Reps :=
  (Quot.exists_rep ((surface h).section_exists.choose q)).choose

theorem projected (q : (surface h).Q) :
    (surface h).proj (BorderedWP.toMarkedClass (representative h q)) = q := by
  have e : BorderedWP.toMarkedClass (representative h q) =
      (surface h).section_exists.choose q := (Quot.exists_rep _).choose_spec
  rw [e]
  exact (surface h).section_exists.choose_spec.2 q

def fibreArea (ρ : (surface h).Reps) : ℝ := by
  let Γ := BorderedWP.markedImage ρ
  let m := Fixed.lift ρ
  let _ : DiscreteTopology m.group := lift_discrete (Deck Γ) m
  let _ : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree (Deck Γ) Γ.property.2
  let _ : IsCancelSMul m.group ℍ := lift_free (Deck Γ) m
  exact (OrbitSurface.area m.group univ).toReal

theorem fibreArea_value (ρ : (surface h).Reps) :
    fibreArea h ρ = 2 * Real.pi * (2 * (g : ℝ) - 2) := by
  let Γ := BorderedWP.markedImage ρ
  let m := Fixed.lift ρ
  let _ : DiscreteTopology m.group := lift_discrete (Deck Γ) m
  let _ : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree (Deck Γ) Γ.property.2
  let _ : IsCancelSMul m.group ℍ := lift_free (Deck Γ) m
  have e := actual_reference_pants_marked_convex_core_area (actualWPPants g 0 h) h
    (fun _ => 0) ρ m
  rw [original_convexCoreArea_eq_lift_canonicalArea Γ m,
    BorderedWP.actual_zero_mixed_core_eq_univ (surface h).P ρ,
    canonicalArea_univ _ _ (univInvariant m.group) isClosed_univ,imageDomain_univ,
    Nat.cast_zero,add_zero] at e
  exact e

def movingPoint := ∫ q, fibreArea h (representative h q) ∂(surface h).ν

theorem movingPoint_value :
    movingPoint h = 2 * Real.pi * ((2 * (g : ℝ) - 2) * closedTotal g) := by
  unfold movingPoint
  simp_rw [fibreArea_value]
  rw [integral_const,Measure.real,Fixed.measure_volume,smul_eq_mul]
  change closedTotal g * (2 * Real.pi * (2 * (g : ℝ) - 2)) = _
  ring

end ClosedFibre
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
