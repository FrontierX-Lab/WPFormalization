import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfaceNorm

/-! Count every marked end exactly once and every divisor point with its true order. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open WP.Geometry.Prestable WP.Geometry.SectionConormal
open WP.Geometry.IntrinsicConormalMatching.Coherence
open WP.AlgebraicGeometry.CurveGenus Deligne Deligne.Retained Deligne.Retained.Valuation

local notation "K₀" => Spec (CommRingCat.of ℂ)
namespace Surface
namespace Genus
open Vertical Deligne.Sections Deligne.Graph

open Physical.Holonomy.Goldman.Periods.Filling
open Physical.Liouville Physical.Liouville.Puncture Physical.Boundary
open WP.V5.Local WP.V5.Local.BorderedWP WP.V5.Local.Representation
open Pieces.Moving Pieces.Moving.FibreIntegral MeasureTheory Set InnerProductSpace Laplacian
open scoped Real

variable {g n m : ℕ} {hr : 2 < 2 * g + n}
    {C : StableMarkedCurveFamily K₀ g n} [Smooth C.prestable.projection]
    {R : CofiniteSurfaceGroup} {P : FN.PeripheralSystem R.val m}
    (ρ : MarkedRepresentation P 0)
    (K : Surface hr C ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ CompleteSurface (markedImage ρ))
    (D : Disk C.prestable.projection) {z : ℂ}
attribute [local instance] Deligne.Adjunction.separated
local notation "M" => Deligne.Adjunction.atlas C
local notation "W" q:max => ActualRelativeCanonicalModuleFrame.originalOpen (M q)
local notation "φ" D:max => areaLog (K ∘ parametrization hr D)

variable {j : C.prestable.curve} (B : SignedDegree.Differential (Deligne.Adjunction.atlas C) j)
local notation "ψ" D:max => (logValue (value D j) - φ D)

def sites : Set (Point C.prestable.curve) :=
  range (Disk.places B) ∪ range (cuspPoint ρ K)

def extra (x : Point C.prestable.curve) : ℤ :=
  System.mass (C := C) (cuspPoint ρ K) (fun _ => 1) x

def order (x : Point C.prestable.curve) : ℝ :=
  (Disk.atPoint B x : ℝ) + extra ρ K x

theorem extra_one (i : Fin m) : extra ρ K (cuspPoint ρ K i) = 1 := by
  classical
  unfold extra System.mass
  rw [Finset.sum_eq_single i, ite_eq_left rfl]
  · intro j _ hj
    exact ite_eq_right (fun h => hj ((cuspPoint_injective ρ K) h.symm))
  simp

theorem extra_zero {x : Point C.prestable.curve} (h : ∀ i, x ≠ cuspPoint ρ K i) :
    extra ρ K x = 0 := by
  unfold extra System.mass
  exact Finset.sum_eq_zero fun i _ => ite_eq_right (h i)

theorem order_support {x : Point C.prestable.curve} (h : x ∉ sites ρ K B) :
    order ρ K B x = 0 := by
  have h₁ : ∀ i, x ≠ cuspPoint ρ K i := fun i he => h (Or.inr ⟨i, he.symm⟩)
  have h₂ : Disk.atPoint B x = 0 :=
    Finset.sum_eq_zero fun i _ => ite_eq_right fun e => h (Or.inl ⟨i, e.symm⟩)
  rw [order, h₂, extra_zero _ _ h₁]
  simp

variable (S : System (Drop.forget hr) C) (hs : S.Isolates (sites ρ K B))

include hs in
theorem total_order : (∑ i, order ρ K B ((S.disk i).point 0)) = 2 * (g : ℝ) - 2 + m := by
  let _ := Moving.integral C
  have ha : ∀ i, (S.patch i).protects (Disk.places B) := by
    intro i z hz a he
    exact hs i z hz (Or.inl ⟨a, he.symm⟩)
  have hb : ∀ i, (S.patch i).protects (cuspPoint ρ K) := by
    intro i z hz a he
    exact hs i z hz (Or.inr ⟨a, he.symm⟩)
  have h₁ : (∑ i, Disk.atPoint B ((S.disk i).point 0)) = 2 * (g : ℤ) - 2 := by
    exact (S.sum_mass _ (Disk.indices B) ha (fun a => (B.localExpression a).base)).trans
      (B.total (Deligne.Split.stable_fibre C))
  have h₂ : (∑ i, extra ρ K ((S.disk i).point 0)) = m := by
    refine (S.sum_mass _ (fun _ => 1) hb (fun a => (K.symm (markedCentre ρ a)).ground)).trans ?_
    simp
  simp only [order, Finset.sum_add_distrib, ← Int.cast_sum, h₁, h₂]
  push_cast
  rfl

end Genus
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
