import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicCutData
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicStraighteningArea
import Papers.WP.Proof.Geometry.HyperbolicSmooth

/-! The actual compactly supported cut motion and its coherent annular lifts.
The initial and terminal coordinate curves project to the moving interface. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ENNReal MatrixGroups Manifold Topology UpperHalfPlane
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut FreeLoops
open WP.External.ShortLoopStraighteningGeometry WP.V5.Stage1.FermiCollar

namespace WP.Spectral.RelativeGeodesic

namespace StraighteningTrace

def initialCurve : StraighteningTrace → LiftedCurve
  | .axial c _ _ _ | .cusp c _ _ | .contractible c _ _ _ _ => c

def coordinatePoint (trace : StraighteningTrace) (r s : ℝ) : ℍ :=
  match trace with
  | .axial _ ell _ _ => fermiPoint r (ell * s)
  | .cusp _ _ _ | .contractible _ _ _ _ _ => logHeightPoint r s

def initialPoint (trace : StraighteningTrace) (t : ℝ) : ℍ :=
  trace.coordinatePoint (trace.initialCurve.radial t) (trace.initialCurve.longitudinal t)

/-- The conventional parametrization is available for explicit motions.
The later area comparison also accepts other parametrizations. -/
def affineTerminalCurve (trace : StraighteningTrace) (k : ℕ) : LiftedCurve :=
  match trace with
  | .axial c _ r _ | .cusp c r _ =>
    ⟨fun _ => r k, c.linearLongitudinal, contDiff_const, by
      unfold LiftedCurve.linearLongitudinal
      fun_prop, rfl⟩
  | .contractible _ terminal _ _ _ => terminal k

theorem affineTerminalCurve_model (trace : StraighteningTrace) (k : ℕ) :
    trace.IsTerminalCurve k (trace.affineTerminalCurve k) := by
  cases trace <;> simp [IsTerminalCurve, affineTerminalCurve]

def curvePoint (trace : StraighteningTrace) (q : LiftedCurve) (t : ℝ) : ℍ :=
  trace.coordinatePoint (q.radial t) (q.longitudinal t)

def terminalPoint (trace : StraighteningTrace) (k : ℕ) (t : ℝ) : ℍ :=
  trace.curvePoint (trace.affineTerminalCurve k) t

private theorem displacement_of_endpoints (tr : StraighteningTrace) (q : LiftedCurve)
    (h : tr.coordinatePoint (q.radial 1) (q.longitudinal 1) =
      tr.coordinatePoint (q.radial 0) (q.longitudinal 0 + tr.initialCurve.displacement)) :
    tr.HasTerminalDisplacement q := by
  cases tr with
  | axial c ell r hr =>
    have he := congrArg (fun p : ℍ => (fermiCoordinates p).2) h
    simp only [coordinatePoint, initialCurve, fermiCoordinates_point] at he
    change ell * (q.longitudinal 1 - q.longitudinal 0) = ell * c.displacement
    rw [mul_sub, he, mul_add, add_sub_cancel_left]
  | cusp c r hr =>
    have he := congrArg (fun p : ℍ => p.re) h
    change q.longitudinal 1 = q.longitudinal 0 + c.displacement at he
    change q.longitudinal 1 - q.longitudinal 0 = c.displacement
    rw [he, add_sub_cancel_left]
  | contractible => trivial

end StraighteningTrace

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  {C : Set ℍ}

/-- One smooth ambient isotopy on the actual orbit surface, with support
compactly contained in the physical interior of the cut. -/
structure CompactCutIsotopy (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (C : Set ℍ) where
  map : ℝ → OrbitSurface Γ ≃ₜ OrbitSurface Γ
  start : map 0 = Homeomorph.refl _
  smooth : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℂ))) 𝓘(ℝ, ℂ) (⊤ : ℕ∞)
    (fun p : ℝ × OrbitSurface Γ => map p.1 p.2)
  smooth_inverse : ∀ t, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) (map t).symm
  supported : ∃ K : Set (OrbitSurface Γ), IsCompact K ∧ K ⊆ interior (imageDomain Γ C) ∧
    ∀ t x, x ∉ K → map t x = x

/-- The image of the actual side at the end of an ambient isotopy. -/
def CompactCutIsotopy.imageSide (motion : CompactCutIsotopy Γ C) (side : Set (Space Γ C)) :
    Set (Space Γ C) :=
  Subtype.val ⁻¹' (motion.map 1 '' (Subtype.val '' side))

/-- The signed sweep uses two coordinate curves genuinely joined by the
lift of the given ambient isotopy. The lift uses one fixed frame and
preserves the original deck relation along the seams of the annulus. -/
structure StraighteningAnnulus {n : ℕ} (f : Fin n → ClosedLoop (Space Γ C))
    (motion : ℕ → CompactCutIsotopy Γ C) where
  trace : Fin n → StraighteningTrace
  frame : Fin n → SL(2, ℝ)
  deck : Fin n → Γ
  deck_coordinates : ∀ i r s,
    (deck i : SL(2, ℝ)) • (frame i • (trace i).coordinatePoint r s) =
      frame i • (trace i).coordinatePoint r (s + (trace i).initialCurve.displacement)
  lift : ℕ → Fin n → C(unitInterval × unitInterval, ℍ)
  projected : ∀ k i t s,
    OrbitSurface.projection Γ (lift k i (t, s)) = (motion k).map t.val ((f i).map s).val
  seam : ∀ k i t, lift k i (t, 1) = (deck i : SL(2, ℝ)) • lift k i (t, 0)
  start : ∀ k i t, lift k i (0, t) = frame i • (trace i).initialPoint t.val
  terminal : ℕ → Fin n → LiftedCurve
  terminal_model : ∀ k i, (trace i).IsTerminalCurve k (terminal k i)
  finish : ∀ k i t, lift k i (1, t) = frame i • (trace i).curvePoint (terminal k i) t.val

namespace StraighteningAnnulus

variable {n : ℕ} {f : Fin n → ClosedLoop (Space Γ C)}
  {motion : ℕ → CompactCutIsotopy Γ C} (A : StraighteningAnnulus f motion)

/-- The Stokes boundary terms are evaluated on the actual lifted endpoint
curves in the same oriented coordinate frame. -/
def endpointSweep (k : ℕ) (i : Fin n) : ℝ :=
  (A.terminal k i).primitiveIntegral (A.trace i).primitiveCoefficient -
    (A.trace i).initialCurve.primitiveIntegral (A.trace i).primitiveCoefficient

/-- The deck seam supplies the signed displacement. No pointwise affine
parametrization of a terminal circle enters its primitive integral. -/
theorem endpointSweep_eq_signedSweep (k : ℕ) (i : Fin n) :
    A.endpointSweep k i = (A.trace i).signedSweep k := by
  let tr := A.trace i
  let q := A.terminal k i
  have hs := A.seam k i 1
  rw [A.finish, A.finish] at hs
  change A.frame i • tr.coordinatePoint (q.radial 1) (q.longitudinal 1) =
    (A.deck i : SL(2, ℝ)) • (A.frame i • tr.coordinatePoint (q.radial 0) (q.longitudinal 0)) at hs
  rw [A.deck_coordinates] at hs
  have hp := (isometry_smul ℍ (A.frame i)).injective hs
  have hD : tr.HasTerminalDisplacement q := tr.displacement_of_endpoints q hp
  change q.primitiveIntegral tr.primitiveCoefficient -
    tr.initialCurve.primitiveIntegral tr.primitiveCoefficient = tr.signedSweep k
  have hLimit : tr.signedLimit = -tr.initialCurve.primitiveIntegral tr.primitiveCoefficient := by
    cases tr <;> rfl
  rw [sub_eq_add_neg, ← hLimit]
  exact tr.primitiveDifference_eq_signedSweep k q (A.terminal_model k i) hD

end StraighteningAnnulus

end WP.Spectral.RelativeGeodesic
