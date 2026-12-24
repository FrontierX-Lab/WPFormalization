import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFilledTransfer

/-! The fibre of the algebraic family is precisely the domain of the marked biholomorphism. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open WP.Geometry.Prestable Pieces
open Collision (stable_succ dimension_succ)
open Physical.Liouville Pieces.Moving.FibreIntegral

namespace Surface

attribute [local instance] finiteType
variable {g n : ℕ} {hr : 2 < 2 * g + n}
variable {j : Index (families hr)} {x : Model (WP.dimension g n)}
    (S : System (Drop.forget hr) ((domains hr).curve j x))
    (hx : x ∈ (domains hr j).coordinates.domain)
    [Smooth ((domains hr).curve j x).prestable.projection]
    {a b : Fin S.size → Model (WP.dimension g n) × ℂ → ℂ}

local notation "χ₀" => System.familyCover S (comparisons hr) hx (dimension_succ hr)
  (atlas hr) (atlas (stable_succ hr))

open Physical.Holonomy.Goldman.Periods WP.V5.Spectral.FilledWeightCocycle
open scoped MatrixGroups

local notation "L₁" i => Patch.familyPoint (System.patch S i) (comparisons hr) hx
  (dimension_succ hr) (atlas hr) (atlas (stable_succ hr))
local notation "μ₀" => System.motion S (comparisons hr) hx (dimension_succ hr)
  (atlas hr) (atlas (stable_succ hr))

local notation "B₀" => Model (WP.dimension g n)
local notation "X₀" => Point (PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable
  (StableMarkedFamilyOver.family (Pieces.family (domains hr) j))))

open WP.V5.GenuineChildCut WP.V5.Local WP.V5.Local.FN WP.V5.Local.BorderedWP
open WP.V5.Local.Representation
local notation "P₀" => actualWPPeripheral g n hr
local notation "F₀" => actualWPStableFN g n hr 0 (fun _ => le_rfl)

open Function.Periodic
open scoped UpperHalfPlane


open Physical.Holonomy.Goldman.Periods.Filling
open WP.V5.Local.ConformalWitness.CuspDiskFamily

variable (ρ : CuspFamily hr) (F : ∀ y, Point ((domains hr).family j).family.prestable.curve →
  CompleteSurface (markedImage (ρ y)))

local notation "Γ₀" => (fun y => markedImage (ρ y))
local notation "φ₀" i => (fun (y : B₀) (w : ℂ) => F y ((L₁ i) (y, w)))

local notation "C₀" y => Pieces.curve (domains hr) j y
local notation "p₀" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable
  (StableMarkedFamilyOver.family (Pieces.family (domains hr) j)))
local notation "b₀" y => LocalChart.point (FramedChart.coordinates (domains hr j)) y
local notation "π₀" y => pullback.fst p₀ (b₀ y)

variable (y : Model (WP.dimension g n))

def pushed (p : Surface hr (C₀ y)) : X₀ := p.point ≫ (π₀ y)

theorem pushed_point {p : X₀} (hp : p ≫ p₀ = b₀ y) :
    ∃ q : Surface hr (C₀ y), pushed (j := j) y q = p := by
  have he : p ≫ p₀ = 𝟙 _ ≫ (b₀ y) := by rw [Category.id_comp, hp]
  exact ⟨⟨pullback.lift p (𝟙 _) he, pullback.lift_snd _ _ _⟩, pullback.lift_fst _ _ _⟩

theorem pushed_mark (k : Fin n) :
    pushed (j := j) y (marked hr k) = (b₀ y) ≫ ((domains hr).family j).family.prestable.marks k :=
  pullback.lift_fst _ _ _

theorem pushed_injective : Function.Injective (pushed (j := j) y) := by
  intro p q he
  apply Surface.ext
  apply pullback.hom_ext
  · exact he
  exact p.ground.trans q.ground.symm

variable [Smooth ((domains hr).curve j y).prestable.projection]

def Uniformizes : Prop :=
  ∃ e : Surface hr (C₀ y) ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ CompleteSurface (Γ₀ y),
    (∀ k, e (marked hr k) = markedCentre (ρ y) k) ∧
      ∀ p, F y (pushed (j := j) y p) = e p

theorem Uniformizes.ordinary (h : Uniformizes (j := j) ρ F y) (p : Surface hr (C₀ y)) :
    Ordinary (Γ₀ y) (F y (pushed (j := j) y p)) ↔
      ¬ ∃ k, pushed (j := j) y p = (b₀ y) ≫ ((domains hr).family j).family.prestable.marks k := by
  obtain ⟨e, he, hF⟩ := h
  rw [hF, ordinary_iff (ρ y), not_exists]
  apply forall_congr'
  intro k
  rw [← he, ← pushed_mark (j := j) y k]
  exact not_congr (e.injective.eq_iff.trans (pushed_injective (j := j) y).eq_iff.symm)

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
