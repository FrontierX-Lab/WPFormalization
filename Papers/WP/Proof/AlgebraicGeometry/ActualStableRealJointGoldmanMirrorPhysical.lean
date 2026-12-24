import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanMirrorAxis

/-! Both separating conjugation and the HNN stable letter reverse the FN parameter. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WP.V5.Local.ConformalWitness.ScreenedFiniteCap WPSource

namespace Physical.Holonomy.Goldman.Periods.Reflection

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
local notation "SL₂" => SL(2, ℝ)
local notation "Idx" => Index (families hr)

variable {u u' : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P L}
  {x : RealModel (WP.dimension g n)} {j : Fin (WP.dimension g n)}
  {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P L}

local notation "Z₀" => BorderedWP.toMarkedClass ∘ u
local notation "Z₁" => BorderedWP.toMarkedClass ∘ u'
local notation "J₀" => UpperHalfPlane.J

open WP.Geometry.HyperbolicModel.Axial Classification WP.Geometry.HyperbolicCollar
open WP.V5.Local.CoreMarking
open scoped UpperHalfPlane

local notation "a₀" => (D.axis j).deck
local notation "K" => componentStabilizer (D.axis j) (D.sides j).left
local notation "H" => componentStabilizer (D.axis j) (D.sides j).right

theorem mirror_physical (e : MulAut (Deck G.val))
    (ha : e a₀ = a₀⁻¹)
    (hl : ∀ b ∈ K, e b ∈ K) (hr : ∀ b ∈ H, e b ∈ H)
    (hs : ∀ S : NonseparatingSides (D.sides j), S.stableLetter⁻¹ * e S.stableLetter ∈ K)
    {ρ σ r s : Raw}
    (hρ : ∀ a, r.val.hom a = reflectingPSL (ρ.val.hom (e a)))
    (hσ : ∀ a, s.val.hom a = reflectingPSL (σ.val.hom (e a)))
    {t : ℝ} (ht : BorderedWP.PhysicalTwistRelation D j ρ σ t) :
    BorderedWP.PhysicalTwistRelation D j r s (-t) := by
  have he : r.val.hom a₀ = reflectingPSL ((ρ.val.hom a₀)⁻¹) := by rw [hρ,ha,map_inv]
  have hh (h : ∀ b : K, σ.val.hom b.val = ρ.val.hom b.val) (v : K) :
      s.val.hom v.val = r.val.hom v.val := by
    rw [hρ,hσ,h ⟨_,hl _ v.property⟩]
  obtain ⟨A,hA⟩ := ht
  refine ⟨reverseFrame A,?_⟩
  rcases hA with ⟨hp,hn,hf,hg⟩ | ⟨S,hp,hn,hf,hg⟩
  · refine Or.inl ⟨hp,mirror_frame hn he,hh hf,fun v => ?_⟩
    rw [hρ,hσ,hg ⟨_,hr _ v.property⟩,mirror_translation,map_mul,map_mul,map_inv]
  refine Or.inr ⟨S,hp,mirror_frame hn he,hh hf,?_⟩
  let v : K := ⟨_,hs S⟩
  have hv : e S.stableLetter = S.stableLetter * v.val :=
    (mul_inv_cancel_left _ _).symm
  rw [hσ,hρ,hv,map_mul σ.val.hom,map_mul ρ.val.hom,hg,hf v,mirror_translation,
    mul_assoc,map_mul]

end Physical.Holonomy.Goldman.Periods.Reflection

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
