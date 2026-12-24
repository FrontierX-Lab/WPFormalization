import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistLocalized
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutOutsideReads
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutOutsideRegular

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
local notation "M₁" => actualGeometricMarkingGroup (P₁)
local notation "C₁" => actualBorderedInversePrecompositionAction (P₁) 0 (M₁)
local notation "D₁" => actualWPPants g (n + 1) h₁
local notation "Lw" m:max w:max => (fun y => Outside.distance (m y) (Subtype.val w))

theorem finite_first_derivatives {B I : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [CompleteSpace B] [Finite I] {x : B} {f : I → B → ℝ} {a : B → ℝ}
    (hf : ∀ i, ContDiffAt ℝ 1 (f i) x) (ha : ContDiffAt ℝ 1 a x)
    (h : ∀ᶠ y in 𝓝 x, ∃ i, f i y = a y) :
    ∃ i, f i x = a x ∧ fderiv ℝ (f i) x = fderiv ℝ a x := by
  let : Nonempty I := ⟨h.self_of_nhds.choose⟩
  by_contra hn
  have he : ∀ᶠ y in 𝓝 x, ∀ i, ¬ (f i y = a y ∧ fderiv ℝ (f i) y = fderiv ℝ a y) := by
    apply eventually_all.mpr
    intro i
    by_cases hi : f i x = a x
    · have hd : fderiv ℝ (f i) x ≠ fderiv ℝ a x := fun e => hn ⟨i, hi, e⟩
      have h₀ := (hf i).continuousAt_fderiv one_ne_zero
      have h₁' := ha.continuousAt_fderiv one_ne_zero
      filter_upwards [(h₀.prodMk_nhds h₁').eventually
        (isOpen_ne_fun continuous_fst continuous_snd |>.eventually_mem
          (x := (fderiv ℝ (f i) x, fderiv ℝ a x)) hd)] with y hy heq
      exact hy heq.2
    filter_upwards [((hf i).continuousAt.prodMk_nhds ha.continuousAt).eventually
      (isOpen_ne_fun continuous_fst continuous_snd |>.eventually_mem
        (x := (f i x, a x)) hi)] with y hy heq
    exact hy heq.1
  have hc : ∀ᶠ y in 𝓝 x, ∀ i, ContinuousAt (f i) y :=
    eventually_all.mpr fun i => ((hf i).eventually (by simp)).mono fun _ hy => hy.continuousAt
  obtain ⟨y, hy, i, hi⟩ := Reflection.overlap_patch (he.and
    (((ha.eventually (by simp)).mono fun _ hy => hy.continuousAt).and (hc.and h)))
  exact hy i ⟨hi.self_of_nhds, hi.fderiv_eq⟩

theorem distance_match {x : E} {m m' : E → X₁} (hm : Represented m x)
    (hm' : Represented m' x) (ho : ∀ᶠ y in 𝓝 x, π₁ (m y) = π₁ (m' y))
    (w : Outside.curves (P₁) 0 t.succ) (hw : Outside.distance (m x) w.val < 1 / 2) :
    ∃ v : Outside.curves (P₁) 0 t.succ, Outside.distance (m' x) v.val =
      Outside.distance (m x) w.val ∧ fderiv ℝ (Lw m' v) x = fderiv ℝ (Lw m w) x := by
  obtain ⟨T, hT⟩ := Outside.nearby (D₁) 0 t.succ (m' x)
  have hd := Outside.distance_regular hm w
  have he : ∀ᶠ y in 𝓝 x, ∃ v : ↥T, Outside.distance (m' y) v.val.val =
      Outside.distance (m y) w.val := by
    filter_upwards [ho, hm'.continuous.eventually hT, hd.continuousAt.eventually
      (gt_mem_nhds hw)] with y hy ht hl
    obtain ⟨b, hb⟩ := ((C₁).orbit_fibres _ _).mp hy
    obtain ⟨v, hv⟩ := Outside.distance_moved 0 t.succ b w
    have hve : Outside.distance (m' y) v.val = Outside.distance (m y) w.val := by
      rw [← hb]
      exact hv _
    exact ⟨⟨v, ht v (hve.trans_lt hl)⟩, hve⟩
  obtain ⟨v, hv⟩ := finite_first_derivatives
    (f := fun v : ↥T => Lw m' (v.val)) (fun v => Outside.distance_regular hm' v.val) hd he
  exact ⟨v.val, hv⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
