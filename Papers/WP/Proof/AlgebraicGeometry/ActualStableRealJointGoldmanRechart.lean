import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanSection

/-! Twist differences with respect to the smooth cuff section. -/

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


variable {r : (Fin (pantsDimension g n) → ℝ) → RealModel (WP.dimension g n)}

def offset (u : V → Raw) (r : L₀ → V) (q : X₀) : L₀ :=
  raw F q - raw F (toMarkedClass (u (r (waist D q))))

def rechart (u : V → Raw) (r : L₀ → V) (q : X₀) : V :=
  (split g n).symm (waist D q, offset F u r q)

def reassemble (u : V → Raw) (r : L₀ → V) (z : V) : X₀ :=
  shift F (toMarkedClass (u (r (split g n z).1))) (split g n z).2

local notation "q₀" => toMarkedClass (u x)
local notation "l₁" => waist D (toMarkedClass (u x))

theorem undo_rechart
    (hr : ∀ᶠ s in 𝓝 (l₁), waist D (toMarkedClass (u (r s))) = s) :
    (reassemble F u r ∘ rechart F u r) =ᶠ[𝓝 (q₀)] id := by
  filter_upwards [(waist_continuous F).continuousAt.eventually hr] with q hq
  rw [Function.comp_apply,rechart,reassemble,MeasurableEquiv.apply_symm_apply]
  exact shift_gap F _ _ (equal_logs hq)

theorem continuous_rechart (hu : Regular u x) (hs : ContDiffAt ℝ 1 r (l₁))
    (he : r (l₁) = x) : ContinuousAt (rechart F u r) (q₀) := by
  have hw := (waist_continuous F).continuousAt (x := q₀)
  have hv : ContinuousAt (Z₀) (r (l₁)) := by
    rw [he]
    exact (represented_raw hu).continuous
  have hd : ContinuousAt (offset F u r) (q₀) :=
    (raw_continuous F).continuousAt.sub ((raw_continuous F).continuousAt.comp
      (hv.comp (f := r ∘ waist D) (hs.continuousAt.comp hw)))
  have hh : ContDiffAt ℝ 1 (fun p : L₀ × L₀ => (split g n).symm (p.1,p.2))
      (l₁,offset F u r (q₀)) := split_smooth contDiffAt_fst contDiffAt_snd
  exact hh.continuousAt.comp (f := fun z => (waist D z,offset F u r z)) (hw.prodMk hd)

theorem smooth_rechart (hd : 0 < d₀) (hu : Regular u x) (hs : ContDiffAt ℝ 1 r (l₁))
    (he : r (l₁) = x) (hr : ∀ᶠ s in 𝓝 (l₁), waist D (toMarkedClass (u (r s))) = s) :
    ContDiffAt ℝ 1 (rechart F u r ∘ (Z₀)) x := by
  let v := Z₀
  let k := r ∘ waist D ∘ v
  have hw : ContDiffAt ℝ 1 (waist D ∘ v) x := waist_smooth F hu
  have hk : ContDiffAt ℝ 1 k x := hs.comp x hw
  have ht : ContDiffAt ℝ 1 (fun z => (k z,z)) x := hk.prodMk contDiffAt_id
  have hv : (v,x) ∈ germs g P L := represented_raw hu
  obtain ⟨φ,hφ,hgap⟩ := readout F hd v x hv v x hv rfl
  have hφ' : ContDiffAt ℝ 1 φ (k x,x) := by rw [show k x = x from he]; exact hφ
  have hw' := ht.continuousAt
  have hz : ∀ᶠ p in 𝓝 (k x,x), logs D (v p.1) = logs D (v p.2) →
      φ p = raw F (v p.2) - raw F (v p.1) := by
    rw [show k x = x from he]
    exact hgap
  apply split_smooth hw
  apply (hφ'.comp x (f := fun z => (k z,z)) ht).congr_of_eventuallyEq
  filter_upwards [hw'.eventually hz,hw.continuousAt.eventually hr] with z hh hu'
  exact (hh (equal_logs hu')).symm

theorem regular_reassembly (hs : ContDiffAt ℝ 1 r (l₁))
    (he : r (l₁) = x) (hu : Regular u x) :
    Represented (reassemble F u r) (rechart F u r (q₀)) := by
  let y := rechart F u r (q₀)
  have hy : (split g n y).1 = l₁ := by
    dsimp only [y,rechart]
    rw [MeasurableEquiv.apply_symm_apply]
  have h₁ : ContDiffAt ℝ 1 r (split g n y).1 := hy.symm ▸ hs
  have hv := hu.comp (h₁.comp y (split_projections y).1) (by rw [Function.comp_apply,hy,he])
  obtain ⟨w,hw,hq⟩ := hv.shift_all F (split_projections y).2
  exact ⟨w,hw,Eventually.of_forall hq⟩

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
