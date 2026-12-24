import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistStackShift

/-! Local tests for logarithms along a transverse waist orbit. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Metric
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Cohomology
open WP.Geometry.Prestable ComplexEtale Forget Pieces Forget.Descent
open Collision (stable_succ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)
attribute [local instance] finiteType
local notation "S₀" => arrows hr
local notation "Y₀" => realDiagram S₀
local notation "d₀" => WP.dimension g (n + 1)
local notation "J₀" => Index (families (stable_succ hr))
local notation "V" => Model d₀
local notation "c₁" => complexify d₀
local notation "c₂" => ContinuousLinearEquiv.symm c₁
local notation "Q" => source hr
local notation "D₀" i:max => LocalChart.domain (FramedChart.coordinates (Q i))
local notation "H₀" => cover hr
variable (t : Fin n)

open WP.External.TopPairing WP.External OpenSmoothChartArrows WP.V5.GenuineChildCut
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource
open WP.V5.Local.BorderedWP
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Physical.Holonomy.Goldman.Periods Physical.Holonomy.Goldman.Periods.Filling
open Surface Surface.Realizable Physical Physical.Surgery ShortExit
open Reflection Developing.Mirror Origin Origin.Observation
open scoped UpperHalfPlane MatrixGroups
local notation "h₁" => stable_succ hr
local notation "P₁" => actualWPPeripheral g (n + 1) h₁
local notation "R₁" => actualWPReference g (n + 1) h₁
local notation "Raw" => BorderedWP.MarkedRepresentation P₁ 0
local notation "X₁" => BorderedWP.MarkedClass P₁ 0
local notation "I₁" => Fin d₀
local notation "β" => Deck (Subtype.val (R₁))
local notation "PM" y:max => pairMoment 0 (Fin.succ t) (forgetMarking (P₁) 0 y)

open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.Geometry.HyperbolicModel

open Physical.Boundary Physical.SmoothCurves Physical.Weak
open WP.V5.Local.WeilPetersson
variable {hr} {t} {a : ℝ} (K : MeasuredCut hr t a)
local notation "A" => Fin d₀ → ℝ
local notation "E" => RealModel d₀
local notation "π₁" => forgetMarking (P₁) 0
local notation "J" l:max => Cutoff.target (FiniteCover.piece (H₀) l)
local notation "σ" i:max => OpenLineSection.coord (sectionAt hr t) i
local notation "N" => Fin (Exists.choose (Drop.finite hr))
local notation "Y" i:max x:max => Pieces.curve (Q) i (c₁ x)

open Physical.Holonomy
local notation "up" => ((0, 1, 0, 1) : Slot)
local notation "C₁" => actualBorderedInversePrecompositionAction (P₁) 0
  (actualGeometricMarkingGroup (P₁))

theorem waist_plot {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {m : Z → X₁} {x : Z} (hm : Represented m x) : MarkedPlot hr m x := by
  refine ⟨hm.continuous, ?_⟩
  intro D F b
  let m' := BorderedWP.move (P₁) 0 (C₁) b ∘ m
  have hm' : Represented m' x := hm.move (C₁) b
  have hw : ContDiffAt ℝ 1 (waist D ∘ m') x := contDiffAt_pi.mpr (hm'.cuff_regular F)
  have he : (fun y => ((intrinsicFN F).chart (m' y)).val) =
      fun y => ((waist D ∘ m') y, (axialList (leftProbe F) (rightProbe F) ∘ m') y) := by
    funext y
    rw [Function.comp_apply, waist_chart F]
    rfl
  change ContDiffAt ℝ 1 (fun y => ((intrinsicFN F).chart (m' y)).val) x
  rw [he]
  refine hw.prodMk (contDiffAt_pi.mpr fun j => ?_)
  exact ((hm'.observation (leftProbe F j) ((rightProbe F j).b, up)).log
    (upper_square_pos (probes_around F j).1.1 (m' x)).ne').div_const 2

theorem waistStack_plot {D : ReferencePants (R₁) (P₁) g}
    (F : ClassicalFNCoordinates D 0) (S : List I₁)
    {m : E → X₁} {x : E} (hm : Represented m x) (u : A) :
    MarkedPlot hr (fun z : E × (A) => waistStack hr F S z.2 (m z.1)) (x, u) := by
  apply waist_plot
  induction S with
  | nil =>
    obtain ⟨r, hr', he⟩ := hm
    refine ⟨_, hr'.comp (a := Prod.fst) contDiffAt_fst rfl, ?_⟩
    filter_upwards [(continuous_fst.tendsto (x, u)).eventually he] with z hz
    exact hz
  | cons j S ih =>
    let f := fun z : E × (A) => waistStack hr F S z.2 (m z.1)
    have hc : ContDiffAt ℝ 1 (fun z : E × (A) => z.2 j * cuff D j (f z)) (x, u) :=
      (show ContDiffAt ℝ 1 (fun z : E × (A) => z.2 j) (x, u) by fun_prop).mul
        (ih.cuff_regular F j)
    obtain ⟨r, hr', he⟩ := ih
    refine ⟨_, hr'.turns F j hc, ?_⟩
    filter_upwards [he] with z hz
    apply (coords_measurable F).injective
    change toMarkedClass (r z) = f z at hz
    change coords F (toMarkedClass (turn F (r z) j (z.2 j * cuff D j (f z)))) =
      coords F (waistTurn F j (z.2 j) (f z))
    rw [twist_affine F _ _ _ _ (turn_eq F (r z) j _), hz, waistTurn_coords]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
