import Papers.WP.Proof.Geometry.ActualFiniteCutPrimitiveGeometry
import Papers.WP.Proof.External.ShortLoopStraighteningGeometry
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualPerimeter

/-! The sides and interfaces in M.1 on the original quotient of the convex
piece. These definitions quantify over curves and sets on that same surface. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.External.ShortLoopStraighteningGeometry

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (C : Set ℍ)

/-- The physical interior of the piece, in its intrinsic closed carrier. -/
def relativeInterior : Set (Space Γ C) :=
  Subtype.val ⁻¹' interior (imageDomain Γ C)

/-- Only the interior portion of the relative frontier contributes length. -/
def relativeCutLength (D : Set (Space Γ C)) : ℝ≥0∞ :=
  (Measure.hausdorffMeasure 1 : Measure (Space Γ C)) (frontier D ∩ relativeInterior Γ C)

/-- The smaller of the two side areas in the original measure. -/
def smallerSideArea (D : Set (Space Γ C)) : ℝ :=
  min ((canonicalArea Γ C).real D)
    ((canonicalArea Γ C).real univ - (canonicalArea Γ C).real D)

/-- Immersion in a genuine local lift to the upper half plane. -/
def regularOrbitCurveAt (p : ℝ → OrbitSurface Γ) (t : ℝ) : Prop :=
  ∃ q : ℝ → ℍ, p =ᶠ[𝓝 t] OrbitSurface.projection Γ ∘ q ∧
    ContDiffAt ℝ (⊤ : ℕ∞) (fun s => (q s : ℂ)) t ∧ deriv (fun s => (q s : ℂ)) t ≠ 0

/-- A smooth immersed periodic parametrization of the specified original loop. -/
def smoothClosedLoop (f : ClosedLoop (Space Γ C)) : Prop :=
  ∃ p : ℝ → OrbitSurface Γ, Function.Periodic p 1 ∧
    (∀ t : unitInterval, p t.val = (f.map t).val) ∧ ∀ t, regularOrbitCurveAt Γ p t

/-- The endpoint lift crosses a smooth local defining function of the
actual closed convex domain with nonzero normal velocity. -/
def orbitCurveTransverseAt (p : ℝ → OrbitSurface Γ) (t : ℝ) : Prop :=
  ∃ (q : ℝ → ℍ) (ρ : ℂ → ℝ), p =ᶠ[𝓝 t] OrbitSurface.projection Γ ∘ q ∧
    ContDiffAt ℝ (⊤ : ℕ∞) (fun s => (q s : ℂ)) t ∧
    ContDiffAt ℝ (⊤ : ℕ∞) ρ (q t : ℂ) ∧ ρ (q t : ℂ) = 0 ∧
    (∀ᶠ x : ℍ in 𝓝 (q t), x ∈ C ↔ 0 ≤ ρ (x : ℂ)) ∧
    deriv (fun s => ρ (q s : ℂ)) t ≠ 0

/-- A compact embedded smooth proper arc meeting both physical boundary
endpoints transversely. The parametrization extends smoothly across each end. -/
def smoothProperArc (f : C(unitInterval, Space Γ C)) : Prop :=
  Function.Injective f ∧ f 0 ∉ relativeInterior Γ C ∧ f 1 ∉ relativeInterior Γ C ∧
  (∀ t ∈ Ioo (0 : unitInterval) 1, f t ∈ relativeInterior Γ C) ∧
  ∃ p : ℝ → OrbitSurface Γ,
    (∀ t : unitInterval, p t.val = (f t).val) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, regularOrbitCurveAt Γ p t) ∧
    orbitCurveTransverseAt Γ C p 0 ∧ orbitCurveTransverseAt Γ C p 1

/-- A finite relative interface on one actual side. Regular openness
excludes a slit with the same side on both faces. -/
def SmoothRelativeCut (D : Set (Space Γ C)) : Prop :=
  IsOpen D ∧ interior (closure D) = D ∧
  ∃ (n m : ℕ) (f : Fin n → ClosedLoop (Space Γ C))
      (a : Fin m → C(unitInterval, Space Γ C)),
    (∀ i, (f i).Simple ∧ smoothClosedLoop Γ C (f i) ∧
      (f i).trace ⊆ relativeInterior Γ C) ∧
    (∀ j, smoothProperArc Γ C (a j)) ∧
    Pairwise (fun i j => Disjoint (f i).trace (f j).trace) ∧
    Pairwise (fun i j => Disjoint (range (a i)) (range (a j))) ∧
    (∀ i j, Disjoint (f i).trace (range (a j))) ∧
    frontier D = (⋃ i, (f i).trace) ∪ ⋃ j, range (a j)

/-- An actual finite smooth interface consisting entirely of closed internal curves. -/
def SmoothInternalCut (D : Set (Space Γ C)) : Prop :=
  IsOpen D ∧ interior (closure D) = D ∧
  ∃ (n : ℕ) (f : Fin n → ClosedLoop (Space Γ C)),
    (∀ i, (f i).Simple ∧ smoothClosedLoop Γ C (f i) ∧
      (f i).trace ⊆ relativeInterior Γ C) ∧
    Pairwise (fun i j => Disjoint (f i).trace (f j).trace) ∧
    frontier D = ⋃ i, (f i).trace

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "ΔY" => pieceGroup Δ F z
local notation "Y" => pieceDomain Δ F z
local notation "traceY" => finiteCutTrace Δ hf F hs hd z hz

/-- The actual geodesic frontier between the two sides. Every curve in the
family is used, and all its points lie in the physical interior. -/
structure FiniteGeodesicPartition (D : Set (Space ΔY Y)) where
  family : Finset (Classes.Primitive ΔY)
  simple : ∀ c ∈ family,
    InjOn (OrbitSurface.projection ΔY ∘ (Classes.representative ΔY c).axis)
      (Ico 0 (Classes.length ΔY c))
  disjoint : ∀ c ∈ family, ∀ d ∈ family, c ≠ d → Disjoint (traceY c) (traceY d)
  internal : ∀ c ∈ family, traceY c ⊆ relativeInterior ΔY Y
  isOpen : IsOpen D
  regularOpen : interior (closure D) = D
  frontier_eq : frontier D = ⋃ c ∈ family, traceY c

/-- Length is the sum of the original geodesic periods, each counted once. -/
def FiniteGeodesicPartition.length {D : Set (Space ΔY Y)}
    (P : FiniteGeodesicPartition Δ hf F hs hd z hz D) : ℝ :=
  ∑ c ∈ P.family, Classes.length ΔY c

include hz in
theorem finiteCut_relativeInterior_eq :
    relativeInterior ΔY Y = Subtype.val ⁻¹' componentOrbitImage Δ F z := by
  unfold relativeInterior
  rw [componentOrbitImage_eq_domain_interior Δ F z hz]

end WP.Spectral.RelativeGeodesic
