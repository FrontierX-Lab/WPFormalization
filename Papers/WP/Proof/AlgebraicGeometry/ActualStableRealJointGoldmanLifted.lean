import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanLengthChart

/-! Vanishing deformation forces the lifted variation to be a change of base frame. -/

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


variable {U : Set ℂ} {o : ℂ} {δ : Deck G.val → ℂ → ℂ}
    {Z : ℂ → Mat} {v : RealModel (WP.dimension g n)}

theorem flat_cob (hu : Regular u x) (h : Variation u x v U δ Z)
    (hU : Convex ℝ U) (ho : IsOpen U) (hz : o ∈ U) (hm : ∀ a, MapsTo (δ a) U U)
    (hd : DifferentiableOn ℝ Z U) (he : ∀ y ∈ U, fderiv ℝ Z y = 0) :
    velocity hu v = cob (u x) (Z o) := by
  have ht : EqOn Z (fun _ => Z o) U := by
    apply hU.eqOn_of_fderivWithin_eq hd (differentiableOn_const (Z o))
      ho.uniqueDiffOn _ hz rfl
    intro y hy
    rw [fderivWithin_of_isOpen ho hy,fderivWithin_of_isOpen ho hy,he _ hy]
    simp
  funext a
  have hh := equivariance hu h (hm a) hz
  rw [ht (hm _ hz)] at hh
  exact (eq_sub_iff_add_eq.mpr hh.symm)

theorem zero_deformation {l : S.Index} {p : ℂ}
    (h : Physical.Liouville.tangent J₀ (φ l) (c₀ v) (c₀ x, p) = 0) (w : ℂ) :
    deformation J₀ (φ l) (c₀ v) (c₀ x, p) w = 0 := by
  unfold Physical.Liouville.tangent at h
  simp only [deformation,beltrami,h]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Physical.Liouville.beta,sl]

def Lifted (φ : S.Index → Model d₀ × ℂ → ℝ) (u : V → Raw) : Prop :=
  ∀ v : V, ∃ (U : Set ℂ) (o : ℂ) (δ : Word → ℂ → ℂ) (Z : ℂ → Mat),
    Variation u x v U δ Z ∧ Convex ℝ U ∧ IsOpen U ∧ o ∈ U ∧ (∀ a, MapsTo (δ a) U U) ∧
    DifferentiableOn ℝ Z U ∧ ∀ y ∈ U, ∃ (l : S.Index) (p : ℂ) (r : PSL2) (A : ℂ →L[ℝ] ℂ),
      0 < wt S l p ∧ ∀ w, fderiv ℝ Z y w =
        act r (deformation J₀ (φ l) (c₀ v) (c₀ x, p) (A w))

theorem detects_lengths (hu : Regular u x) (hl : LengthChart u x) (h : Lifted S φ u)
    (hw : ∀ l p, 0 ≤ wt S l p) : detected S φ := by
  let _ := S.finite
  refine ⟨hw,fun v hv => ?_⟩
  obtain ⟨U,o,δ,Z,hv',hU,ho,hz,hm,hd,he⟩ := h v
  by_contra! ht
  apply hv
  apply length_rigid hu hl
  apply flat_cob hu hv' hU ho hz hm hd
  intro y hy
  obtain ⟨l,p,r,A,hp,hq⟩ := he y hy
  ext1 w
  rw [hq,zero_deformation S (ht l p hp),map_zero]
  rfl

theorem frame_law_of_lengths {J : Identification g C}
    (h : ∀ i, ∀ y ∈ smoothOpen hr i, ∃ u : V → Raw, ∀ᶠ z in 𝓝 y,
    ∃ h : Smooth ((domains hr).curve i (complexify _ z)).prestable.projection,
      J.proj ((domains hr).curve i (complexify _ z)) h =
        forgetMarking P L (toMarkedClass (u z)) ∧
      𝓝 (toMarkedClass (u z)) ≤ Filter.map (BorderedWP.toMarkedClass ∘ u) (𝓝 z) ∧
      Regular u z ∧ LengthChart u z ∧
      ∃ (S : Relative.Symbol (Physical.Liouville.weight N i) (c₀ z))
        (φ : S.Index → Model d₀ × ℂ → ℝ),
          (letI := S.finite; Hyperbolic S.curvature φ) ∧ (∀ l p, 0 ≤ wt S l p) ∧
          Lifted S φ u ∧
          ∀ a : M.geometricAut, EquivariantAtlas S D φ (moved C a u)) :
    FrameLaw hr D J N := by
  intro l y hy
  obtain ⟨v,hv⟩ := h l y hy
  refine ⟨v,?_⟩
  filter_upwards [hv] with z hz
  obtain ⟨q,hq,ho,hv,hl,S,φ,he,hw,hz,ha⟩ := hz
  exact ⟨q,hq,ho,hv,S,φ,he,detects_lengths S hv hl hz hw,ha⟩
end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
