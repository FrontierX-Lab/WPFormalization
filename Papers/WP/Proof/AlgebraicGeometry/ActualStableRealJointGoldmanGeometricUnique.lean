import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanGeometricMoved
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanGeometricPairing

/-! Arbitrary choices of local marking give the same centred cuff pairing. -/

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
    (R : ∀ i, Cut D i)
    (hp : ∀ i, ∀ b ∈ ends (R i), ForwardEnd P b) (hc : ∀ i, (ends (R i)).length = n)

include h he R hp hc in
theorem all_surface (hu : Regular u x) (v w : V) :
    cuffPairing (B₀) (Z₀) x v w =
      surfaceFunctional hu (R j) (fun b hb => (hp j b hb).peripheral) w v := by
  by_cases hn : n = 0
  · exact closed_centred_surface F e κ hκ h hn R hp hc hu v w
  exact centred_surface F e κ hκ h he (Nat.pos_of_ne_zero hn) R hp hc hu v w

include h he R hp hc in
theorem all_moved (i : Fin d₀) (hu : Regular u x) (b : MappingClass P M) (v w : V) :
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
  exact (all_surface F e κ hκ h he R hp hc (j := i) (regular_moved C a hu) v w).trans
    (geometric_moved C a hu (R i) _ (hc i) v w)

include C h he R hp hc in
theorem all_unique [Countable (MappingClass P M)] (i : Fin d₀)
    (hu : Regular u x) (hu' : Regular u' x)
    (hm : ∀ᶠ z in 𝓝 x, forgetMarking P L (toMarkedClass (u z)) =
      forgetMarking P L (toMarkedClass (u' z))) (v w : V) :
    cuffPairing (B₀) (Z₀) x v w =
      cuffPairing (B₀) (toMarkedClass ∘ u') x v w := by
  have : T2Space (MarkedClass P L) := F.chart.isEmbedding.t2Space
  let f (b : MappingClass P M) := BorderedWP.move P L C b ∘ (Z₀)
  let q := BorderedWP.toMarkedClass ∘ u'
  let p (z : V) := Regular u z ∧
    cuffPairing (B₀) (Z₀) z v w ≠ cuffPairing (B₀) q z v w
  by_contra hne
  have hk := ((centred_continuous F e κ hκ h (represented_raw hu) v w).sub
    (centred_continuous F e κ hκ h (represented_raw hu') v w)).eventually_ne
      (sub_ne_zero.mpr hne)
  have hl : ∀ᶠ z in 𝓝 x, p z ∧ ContinuousAt q z ∧
      (∀ b, ContinuousAt (f b) z) ∧ ∃ b, f b z = q z := by
    filter_upwards [regular_near hu, regular_near hu', hm, hk] with z hz hg hy ht
    exact ⟨⟨hz, sub_ne_zero.mp ht⟩, (represented_raw hg).continuous,
      fun b => ((represented_raw hz).move C b).continuous, (C.orbit_fibres _ _).mp hy⟩
  obtain ⟨y, ⟨hy, hy'⟩, b, hg⟩ := overlap_patch hl
  have h₁ := all_surface F e κ hκ h he R hp hc (j := i) hy v w
  have h₂ := all_moved F C e κ hκ h he R hp hc i hy b v w
  exact hy' (h₁.trans (h₂.symm.trans (cuff_germ (B₀) hg v w)))

end Reflection

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
