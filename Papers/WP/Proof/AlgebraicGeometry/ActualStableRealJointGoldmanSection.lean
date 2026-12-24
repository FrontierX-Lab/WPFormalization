import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanSpectrum

/-! The cuff section obtained by keeping all transverse lengths fixed. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

variable {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : BorderedWP.ClassicalFNCoordinates D L)


variable {M : WPSource.GeometricMarkingGroup P}
  {C : BorderedWP.InversePrecompositionAction P L M}

open SmoothCurves WPSource
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal

open scoped MatrixGroups
open WP.V5.Local.BasedCarrier WP.V5.Local.BorderedWP.TraceCoordinates
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.V5.Stage1.MarkedPantsFamilyProposal WP.V5.Task2.CriticalMoving
open WP.V5.Spectral.ParabolicPairProof

namespace Holonomy
local notation "axialDiagonal" => WP.Geometry.HyperbolicModel.Axial.diagonal
local notation "SL₂" => SL(2, ℝ)
local notation "Raw" => BorderedWP.MarkedRepresentation P L
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "L₀" => (Fin (pantsDimension g n) → ℝ)

namespace Goldman
namespace Periods
open scoped Matrix.Norms.Elementwise



local notation "Word" => Deck G.val
local notation "Co" => (Deck G.val → Mat)



open Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP



variable {hr} {N : Scalar hr L} {i : Index (families hr)}
    {x : RealModel (WP.dimension g n)}
    {u : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P L}
    {hu : Regular u x}
    (S : Relative.Symbol (Physical.Liouville.weight N i) (complexify (WP.dimension g n) x))
    {φ : S.Index → Model (WP.dimension g n) × ℂ → ℝ}

local notation "c₀" => complexify (WP.dimension g n)
local notation "J₀" => Hermitian.J (WP.dimension g n)


open Origin Observation
local notation "Slots" => Fin (2 * WP.dimension g n)
local notation "Z₀" => BorderedWP.toMarkedClass ∘ u


def waist (D : ReferencePants G P g) (q : X₀) : L₀ := fun i => cuff D i q

theorem waist_chart (q : X₀) : waist D q = (F.chart q).val.1 :=
  funext fun i => (chart_length F q i).symm

include F in
theorem waist_continuous : Continuous (waist D : X₀ → L₀) := by
  rw [show (waist D : X₀ → L₀) = fun q => (F.chart q).val.1 from funext (waist_chart F)]
  exact continuous_fst.comp (continuous_subtype_val.comp F.chart.continuous)

theorem raw_continuous : Continuous (raw F) :=
  continuous_snd.comp (continuous_subtype_val.comp F.chart.continuous)

theorem split_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E → L₀} {z : E} (ha : ContDiffAt ℝ 1 a z) (hb : ContDiffAt ℝ 1 b z) :
    ContDiffAt ℝ 1 (fun t => (split g n).symm (a t,b t)) z := by
  apply contDiffAt_pi.mpr
  intro j
  obtain ⟨w,rfl⟩ := (ordered d₀).surjective j
  cases w with
  | inl i =>
    change ContDiffAt ℝ 1 (fun t => (split g n ((split g n).symm (a t,b t))).1 i) z
    simp only [MeasurableEquiv.apply_symm_apply]
    exact contDiffAt_pi.mp ha i
  | inr i =>
    change ContDiffAt ℝ 1 (fun t => (split g n ((split g n).symm (a t,b t))).2 i) z
    simp only [MeasurableEquiv.apply_symm_apply]
    exact contDiffAt_pi.mp hb i

theorem split_projections (x : V) :
    ContDiffAt ℝ 1 (fun z => (split g n z).1) x ∧
      ContDiffAt ℝ 1 (fun z => (split g n z).2) x := by
  constructor <;> apply contDiffAt_pi.mpr <;> intro j <;>
    exact contDiffAt_pi.mp (contDiffAt_id (x := x)) _

include F in
theorem waist_smooth (hu : Regular u x) : ContDiffAt ℝ 1 (waist D ∘ (Z₀)) x :=
  contDiffAt_pi.mpr ((represented_raw hu).cuff_regular F)

include F in
theorem waist_lengths {a : Slots → Word}
    (ha : ∀ j, a (ordered d₀ (.inl j)) = (D.axis j).deck) (z : V) :
    waist D (toMarkedClass (u z)) = (split g n (lengths u a z)).1 := by
  funext j
  change cuff D j _ = physicalLength ((u z).val.hom (a (ordered d₀ (.inl j))))
  rw [ha,← chart_length F,F.actualLength]

include F in
theorem waist_section (hu : Regular u x) (h : TestCurves D u x) :
    let l := waist D (toMarkedClass (u x))
    ∃ r : L₀ → V, ContDiffAt ℝ 1 r l ∧ r l = x ∧
      ∀ᶠ s in 𝓝 l, waist D (toMarkedClass (u (r s))) = s := by
  obtain ⟨a,ha,hq,hd⟩ := h
  obtain ⟨b,hb,he,hr⟩ := test_inverse hu hq hd
  let w := lengths u a x
  let k := fun t => (split g n).symm (t,(split g n w).2)
  let l := waist D (toMarkedClass (u x))
  have hk : k l = w := by
    dsimp only [k,l]
    rw [waist_lengths F ha]
    exact MeasurableEquiv.symm_apply_apply _ _
  have hs : ContDiffAt ℝ 1 k l := split_smooth contDiffAt_id contDiffAt_const
  have htt : Tendsto k (𝓝 l) (𝓝 w) := hk ▸ hs.continuousAt.tendsto
  refine ⟨b ∘ k,?_,?_,?_⟩
  · apply ContDiffAt.comp l _ hs
    rw [hk]
    exact hb
  · exact (congrArg b hk).trans he.self_of_nhds
  filter_upwards [htt.eventually hr] with t ht
  rw [waist_lengths F ha,Function.comp_apply,ht]
  exact congrArg Prod.fst ((split g n).apply_symm_apply _)

theorem equal_logs {p q : X₀} (h : waist D p = waist D q) : logs D p = logs D q :=
  funext fun j => congrArg Real.log (congrFun h j)

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
