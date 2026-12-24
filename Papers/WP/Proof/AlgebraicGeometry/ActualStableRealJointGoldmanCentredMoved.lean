import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanSingleUnique
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanCentredSmooth
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanCentredSurface
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanPointedMirror

/-! Mapping classes preserve the centred cuff pairing in every positive puncture count. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource

namespace Physical.Holonomy.Goldman.Periods

open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise

variable {g n : ℕ} {hr : 2 < 2 * g + n}
  {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : ClassicalFNCoordinates D L)
  {M : WPSource.GeometricMarkingGroup P}
  (C : BorderedWP.InversePrecompositionAction P L M)

local notation "d₀" => WP.dimension g n
local notation "V" => RealModel (WP.dimension g n)
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "Word" => Deck G.val
local notation "Raw" => BorderedWP.MarkedRepresentation P L
local notation "Idx" => Index (families hr)

variable {u u' : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P L}
  {x : RealModel (WP.dimension g n)} {j : Fin (WP.dimension g n)}
  {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P L}

local notation "Z₀" => BorderedWP.toMarkedClass ∘ u


open WP.V5.Local.ConformalWitness.ScreenedFiniteCap

namespace Reflection

variable (e : MulAut (Deck G.val))
  (κ : BorderedWP.MarkedRepresentation P L → BorderedWP.MarkedRepresentation P L)
  (hκ : ∀ (r : BorderedWP.MarkedRepresentation P L) b,
    (κ r).val.hom b = reflectingPSL (r.val.hom (e b)))

local notation "B₀" => centredFN (intrinsicFN F) e κ hκ

variable (h : CuffReversal D e) (he : ∀ i, IsConj (P.generator i)⁻¹ (e (P.generator i)))
    (hn : 0 < n) (R : ∀ i, Cut D i)
    (hp : ∀ i, ∀ b ∈ ends (R i), ForwardEnd P b) (hc : ∀ i, (ends (R i)).length = n)

include h he hn R hp hc in
theorem centred_moved (i : Fin d₀) (hu : Regular u x) (b : MappingClass P M) (v w : V) :
    cuffPairing (B₀) (BorderedWP.move P L C b ∘ (Z₀)) x v w =
      surfaceFunctional hu (R i) (fun a ha => (hp i a ha).peripheral) w v := by
  let _ := M.inner_normal
  obtain ⟨a, hb⟩ := QuotientGroup.mk_surjective (b : M.geometricAut ⧸ M.inner)
  change mappingClassOf P M a = b at hb
  subst b
  have hq : BorderedWP.move P L C (mappingClassOf P M a) ∘ (Z₀) =
      BorderedWP.toMarkedClass ∘ moved C a u :=
    funext fun z => C.on_representatives a (u z)
  rw [hq]
  exact (centred_surface F e κ hκ h he hn R hp hc (j := i) (regular_moved C a hu) v w).trans
    (pointed_moved C hn a hu (R i) _ v w)

include h in
theorem centred_continuous (hu : Represented m x) (v w : V) :
    ContinuousAt (fun z => cuffPairing (B₀) m z v w) x := by
  have ht := (smooth_parameters _ (centred_represented F e κ hκ h hu)).2
  unfold ContinuousAt cuffPairing angleVelocity dir
  refine tendsto_finsetSum _ fun i _ => ?_
  have h₁ := (ht i).1.continuousAt_fderiv one_ne_zero
  have h₂ := (ht i).2.continuousAt_fderiv one_ne_zero
  exact ((h₁.clm_apply (continuousAt_const (y := v))).mul
    (h₂.clm_apply (continuousAt_const (y := w)))).sub
      ((h₁.clm_apply (continuousAt_const (y := w))).mul
        (h₂.clm_apply (continuousAt_const (y := v))))

end Reflection

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
