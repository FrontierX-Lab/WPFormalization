import Papers.WP.Proof.Geometry.FiniteAreaFamilies
import Papers.WP.Proof.Geometry.StandardCollarAreaLower
import Papers.WP.Proof.Geometry.PrimitiveStandardCollars
import Papers.WP.Proof.Geometry.ShortPrimitiveDisjoint

noncomputable section
open scoped MatrixGroups UpperHalfPlane ENNReal
open Set Metric MeasureTheory
open WP.External.HyperbolicPacking

namespace WP.Geometry.HyperbolicCollar
open HyperbolicModel PrimitiveAxisBridge HyperbolicThin

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The standard metric collar of the already constructed actual primitive
class, before packaging its finite short spectrum as PrimitiveGeometry. -/
abbrev classCollar (c : Classes.Primitive Γ) : Set (OrbitSurface Γ) :=
  {p | infDist p (Classes.trace Γ c) <
    Real.arsinh (1 / Real.sinh (Classes.length Γ c / 2))}

omit [IsCancelSMul Γ ℍ] in
theorem measurableSet_classCollar (c : Classes.Primitive Γ) :
    MeasurableSet (classCollar Γ c) :=
  (isOpen_lt (continuous_infDist_pt _) continuous_const).measurableSet

/-- The real short-simple theorem instantiates the actual collar area.
There is no assumed simplicity, PackingClassics or finite short list. -/
theorem classCollar_area_of_short (c : Classes.Primitive Γ)
    (hc : Classes.length Γ c < 2 * epsilon) :
    OrbitSurface.area Γ (classCollar Γ c) =
      ENNReal.ofReal (2 * Classes.length Γ c / Real.sinh (Classes.length Γ c / 2)) :=
  primitiveAxis_standard_collar_area Γ (Classes.representative Γ c)
    (raw_short_primitiveLoop_simple_original Γ (Classes.representative Γ c) hc)

/-- Distinct short actual primitive classes have disjoint actual collars;
the Simple and trace-disjoint hypotheses have both been proved. -/
theorem classCollars_disjoint_of_short (c d : Classes.Primitive Γ)
    (hc : Classes.length Γ c < 2 * epsilon) (hd : Classes.length Γ d < 2 * epsilon)
    (hne : c ≠ d) : Disjoint (classCollar Γ c) (classCollar Γ d) :=
  primitiveAxis_standard_collars_disjoint Γ (Classes.representative Γ c)
    (Classes.representative Γ d)
    (raw_short_primitiveLoop_simple_original Γ (Classes.representative Γ c) hc)
    (raw_short_primitiveLoop_simple_original Γ (Classes.representative Γ d) hd)
    (short_classes_traces_disjoint Γ c d hc hd hne)

theorem classCollar_area_lower_of_short (c : Classes.Primitive Γ)
    (hc : Classes.length Γ c < 2 * epsilon) :
    ENNReal.ofReal (4 / Real.cosh epsilon) ≤ OrbitSurface.area Γ (classCollar Γ c) := by
  rw [classCollar_area_of_short Γ c hc]
  apply ENNReal.ofReal_le_ofReal
  exact standard_collar_area_lower epsilon (Classes.length Γ c) (by norm_num [epsilon])
    (Classes.representative Γ c).period_pos hc.le

/-- Finiteness of the true length-defined short core set, derived from the
same quotient's finite total area. No PrimitiveGeometry or C.short is used. -/
theorem shortCoreClasses_finite (hfinite : OrbitSurface.area Γ univ ≠ ⊤) :
    Set.Finite {c : Classes.Primitive Γ | Classes.length Γ c < 2 * epsilon} := by
  apply MeasurePacking.finite_family_of_measure_lower_bound (OrbitSurface.area Γ) hfinite
    _ (classCollar Γ) (fun c _ => measurableSet_classCollar Γ c)
    (fun c hc d hd hne => classCollars_disjoint_of_short Γ c d hc hd hne)
    (4 / Real.cosh epsilon) (standard_collar_area_lower_pos epsilon)
  exact fun c hc => classCollar_area_lower_of_short Γ c hc

/-- The resulting finite core list enumerates exactly all actual primitive
classes below the original 2ε cutoff. -/
def shortCoreClasses (hfinite : OrbitSurface.area Γ univ ≠ ⊤) :
    Finset (Classes.Primitive Γ) := (shortCoreClasses_finite Γ hfinite).toFinset

@[simp] theorem mem_shortCoreClasses (hfinite : OrbitSurface.area Γ univ ≠ ⊤)
    (c : Classes.Primitive Γ) :
    c ∈ shortCoreClasses Γ hfinite ↔ Classes.length Γ c < 2 * epsilon :=
  Set.Finite.mem_toFinset _

/-- The original normalization of the core-count/area bound is now proved
for the true finite length-defined core set on the actual quotient. -/
theorem shortCoreClasses_card_area_bound (hfinite : OrbitSurface.area Γ univ ≠ ⊤) :
    ((shortCoreClasses Γ hfinite).card : ℝ) * (4 / Real.cosh epsilon) ≤
      (OrbitSurface.area Γ univ).toReal := by
  apply MeasurePacking.finset_card_mul_le_measure (OrbitSurface.area Γ) hfinite
    (shortCoreClasses Γ hfinite) (classCollar Γ)
    (fun c _ => measurableSet_classCollar Γ c)
    (fun c hc d hd hne => classCollars_disjoint_of_short Γ c d
      ((mem_shortCoreClasses Γ hfinite c).mp hc) ((mem_shortCoreClasses Γ hfinite d).mp hd) hne)
    _ (standard_collar_area_lower_pos epsilon).le
  exact fun c hc => classCollar_area_lower_of_short Γ c ((mem_shortCoreClasses Γ hfinite c).mp hc)

end WP.Geometry.HyperbolicCollar
