import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeShieldBoundary
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutActualReflection
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutPairLimits

/-! The reflected shield meets the boundary only on the collision over a smooth retained fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology
open scoped DirectSum

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Forget Pieces Forget.Descent WP.External.TopPairing
open Collision (stable_succ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)

namespace Drop

attribute [local instance] finiteType
local notation "T₀" => markedProjection hr
local notation "C₀" => sourceConnections hr
local notation "S₀" => arrows hr
local notation "E₀" => exceptionConnection (connections hr) C₀ T₀
local notation "Y₀" => realDiagram S₀
local notation "U₀" => baseCover hr
local notation "V₀" => cover hr

attribute [local instance] OpenSmoothChartArrows.evenCohomologyCommRing
  OpenSmoothChartArrows.evenCohomologyAlgebra

local notation "IC" => OpenSmoothChartArrows.integrateEven Y₀ (WP.dimension g (n + 1))
  (FiniteCover.pair S₀ V₀)

open Physical OpenSmoothChartArrows MeasureTheory WP.External

local notation "d₀" => WP.dimension g (n + 1)
local notation "W₀" => exceptionWeight U₀ V₀ T₀

local notation "hr₁" => stable_succ hr

local notation "J₀" => Index (families hr₁)
local notation "R₁" => comparisons hr₁
local notation "Z₁" => realDiagram R₁
local notation "B₁" => Cutoffs.detConnection (FiniteCover.cutoffs (fullCover hr)) (R₁) (frames hr₁)
local notation "V" => RealModel d₀

open Filter
open scoped _root_.Topology ContDiff
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource WP.V5.GenuineChildCut
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Physical.Holonomy.Goldman.Periods Physical.SmoothCurves
open BorderedWP Origin Physical.Surgery Filter
open scoped _root_.Topology

local notation "P₁" => actualWPPeripheral g (n + 1) (stable_succ hr)
local notation "M₁" => actualGeometricMarkingGroup (P₁)
local notation "C₁" => actualBorderedInversePrecompositionAction (P₁) 0 (M₁)
local notation "D₁" => actualWPPants g (n + 1) (stable_succ hr)
local notation "F₁" => actualWPStableFN g (n + 1) (stable_succ hr) 0 (fun _ => le_rfl)
local notation "ν₁" => actualWPStableMeasure g (n + 1) (stable_succ hr) 0 (fun _ => le_rfl)

open Physical.Boundary

namespace MeasuredCut

variable {hr} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)

local notation "X₁" => BorderedWP.MarkedClass (P₁) 0
local notation "G₁" => actualWPReference g (n + 1) (stable_succ hr)
local notation "mv" => BorderedWP.move (P₁) 0 (C₁)
local notation "π₁" => forgetMarking (P₁) 0
open Physical.Holonomy Weak


open Surface.Realizable WP.V5.Local.WeilPetersson
local notation "Lw" m:max w:max => (fun y => Outside.distance (m y) (Subtype.val w))

local notation "Ω₁" i:max x:max => K.N.metrics.curvature 0 i x
local notation "B₂" j:max i:max x:max => (K.N.metrics.curvature 0 + K.correctionForm j) i x


open _root_.AlgebraicGeometry
local notation "A₀" => domains hr₁
local notation "c₁" => complexify d₀
local notation "F₀" => forget hr

theorem shield_central (hK : ActualReflection hr₁ K.J) {s : ℝ} (hs : 0 < s) (hu : s ≤ 1 / 16)
    (i : J₀) (x : V) (hx : x ∈ (Y₀).chart i) (hn : x ∉ interior hr i)
    (hf : ∃ᶠ y in 𝓝 x, y ∈ interior hr i ∧ K.shield s i y ≠ 0) :
    (sectionAt hr t).coord i x = 0 ∧
    Smooth ((domains hr).curve ((F₀).onIndex i) ((F₀).onChart i (c₁ x))).prestable.projection := by
  have hx' : c₁ x ∈ (source hr i).coordinates.domain := hx
  have hn' : ¬ Smooth ((A₀).curve i (c₁ x)).prestable.projection :=
    fun h => hn ⟨hx,((select hr).choose i).inside hx',h⟩
  apply single_boundary hr i hx' hn' t hs
  obtain ⟨_,e,_,_,he,κ,hκ,hj⟩ := hK
  apply hf.mono
  intro y hy
  let Y := (A₀).curve i (c₁ y)
  let _ : Smooth Y.prestable.projection := hy.1.2.2
  obtain ⟨r,hr'⟩ := Surface.uniformizes hr₁ Y
  refine ⟨hy.1.1,hy.1.2.2,r,hr',shield_forces_single hr hs hu e he r (κ r) (hκ r) t ?_⟩
  intro hf'
  apply hy.2
  unfold shield projection
  rw [K.J.point_eq hr₁ _ _ hy.1.2,hj Y _ r
    (Surface.UniformizedBy.unique hr₁ _ r (Surface.uniformizes hr₁ Y).choose_spec hr')]
  exact hf'

theorem shield_support (hK : ActualReflection hr₁ K.J) {s : ℝ} (hs : 0 < s) (hu : s ≤ 1 / 16)
    (i : J₀) (x : V) (hx : x ∈ (Y₀).chart i) (hn : x ∉ interior hr i)
    (u : ℝ) (hp : 0 < u) :
    ∀ᶠ y in 𝓝 x, y ∈ interior hr i → u < K.moment i y → K.shield s i y = 0 := by
  by_contra! hf
  have hz := (K.shield_central hK hs hu i x hx hn (hf.mono fun _ h => ⟨h.1,h.2.2⟩)).1
  have ht := collision_pair hr (sectionFN (F₁) K.waist) K.O K.J K.reads i (x := x) hx t hz
  have hl : ∀ᶠ y in 𝓝 x, y ∈ smoothOpen hr₁ i → K.moment i y < u :=
    eventually_nhdsWithin_iff.mp (ht.eventually (gt_mem_nhds hp))
  obtain ⟨y,⟨hy,hy',_⟩,hy''⟩ := (hf.and_eventually hl).exists
  exact hy'.not_ge (hy'' hy.2).le


end MeasuredCut

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
