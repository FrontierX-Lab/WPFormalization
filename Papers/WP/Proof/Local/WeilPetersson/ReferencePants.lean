import Papers.WP.Proof.Local.WeilPetersson.GeodesicCut
import Papers.WP.Proof.Local.Targets.FNDomain

/-! A complete reference pants decomposition with actual component topology,
not numerical genus labels on arbitrarily chosen pieces. This is an
uninhabited ordinary geometric specification, with no coordinate chart or
mapping-class/statistical conclusion included. -/

noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups
open Set
namespace WP.V5.Local.FN
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint

def curveTrace {Γ : SurfaceGroup} (a : PSLAxis Γ) : Set (OrbitSurface Γ) :=
  projection Γ '' range a.axis

def surfaceCutComplement {Γ : SurfaceGroup} {m : ℕ} (a : Fin m → PSLAxis Γ) :
    Set (OrbitSurface Γ) := {q | ∀ i, q ∉ curveTrace (a i)}

abbrev SurfaceCutPoint {Γ : SurfaceGroup} {m : ℕ} (a : Fin m → PSLAxis Γ) :=
  ↥(surfaceCutComplement a)

abbrev SurfaceCutComponent {Γ : SurfaceGroup} {m : ℕ} (a : Fin m → PSLAxis Γ) :=
  ConnectedComponents (SurfaceCutPoint a)

abbrev SurfaceComponentPoints {Γ : SurfaceGroup} {m : ℕ} (a : Fin m → PSLAxis Γ)
    (c : SurfaceCutComponent a) := {q : SurfaceCutPoint a // ConnectedComponents.mk q = c}

/-- Interior of an actual topological pair of pants, including the ends
arising from either removed geodesic cuffs or original punctures. -/
abbrev PantsInterior := {z : ℂ // z ≠ 0 ∧ z ≠ 1}

/-- Ordinary reference geometry for the complete cusped FN slice. Every
complementary component has the actual topology of a three-ended sphere;
one-curve decompositions use actual component stabilizers from GeodesicCut. -/
structure ReferencePants (R : CofiniteSurfaceGroup) {n : ℕ}
    (P : PeripheralSystem R.val n) (g : ℕ) where
  stable : WP.Stable g n
  axis : Fin (WP.V5.Local.Statements.pantsDimension g n) → PSLAxis R.val
  simple : ∀ i, Set.InjOn (fun t : ℝ => projection R.val ((axis i).axis t))
    (Ico 0 (axis i).period)
  disjoint : ∀ i j, i ≠ j → Disjoint (curveTrace (axis i)) (curveTrace (axis j))
  componentCount : SurfaceCutComponent axis ≃ Fin (2 * g + n - 2)
  componentTopology : ∀ c : SurfaceCutComponent axis,
    Nonempty (SurfaceComponentPoints axis c ≃ₜ PantsInterior)
  sides : ∀ i, CutSides (axis i)
  presentation : ∀ i,
    SeparatingPresentation.{0} (sides i) ∨
      ∃ S : NonseparatingSides (sides i), NonseparatingPresentation.{0} S

end WP.V5.Local.FN
