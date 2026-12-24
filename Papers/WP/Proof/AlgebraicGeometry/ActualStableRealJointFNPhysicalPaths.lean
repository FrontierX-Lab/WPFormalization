import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualCentredFixedFN
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNScalarComparison

/-! Evaluate the intrinsic deck length and physical twist vector fields in any FN origins. -/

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
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "L₀" => Fin (pantsDimension g n) → ℝ

def rep (x : X₀) : BorderedWP.MarkedRepresentation P L := Quot.out x

theorem rep_class (x : X₀) : BorderedWP.toMarkedClass (rep x) = x := Quot.out_eq x

def cuff (D : ReferencePants G P g) (i : Fin d₀) (x : X₀) : ℝ :=
  physicalLength ((rep x).val.hom (D.axis i).deck)

theorem coords_cuff (i : Fin d₀) (x : X₀) : (split g n (coords F x)).1 i = cuff D i x := by
  simpa only [rep_class,cuff] using coords_length F (rep x) i

def Moves (D : ReferencePants G P g) (i : Fin d₀) (x y : X₀) (t : ℝ) : Prop :=
  ∃ σ, BorderedWP.PhysicalTwistRelation D i (rep x) σ t ∧ BorderedWP.toMarkedClass σ = y

theorem Moves.affine {i : Fin d₀} {x y : X₀} {t : ℝ} (h : Moves D i x y t) :
    coords F y = coords F x + t • twist i := by
  obtain ⟨σ,hs,rfl⟩ := h
  simpa only [rep_class] using twist_affine F (rep x) σ i t hs

include F in
theorem Moves.exists_unique (i : Fin d₀) (x : X₀) (t : ℝ) :
    ∃! y, Moves D i x y t := by
  obtain ⟨σ,hσ,hu⟩ := F.physicalTwists (rep x) i t
  refine ⟨_,⟨σ,hσ,rfl⟩,?_⟩
  rintro y ⟨τ,hτ,rfl⟩
  exact congrArg BorderedWP.toMarkedClass (hu _ hτ)

theorem cuff_derivative (u : V → X₀) (i : Fin d₀) {x : V}
    (h : DifferentiableAt ℝ (coords F ∘ u) x) (v : V) :
    fderiv ℝ (cuff D i ∘ u) x v =
      (split g n (fderiv ℝ (coords F ∘ u) x v)).1 i := by
  let A : V →L[ℝ] ℝ := ContinuousLinearMap.proj (ordered d₀ (.inl i))
  have he : cuff D i ∘ u = A ∘ (coords F ∘ u) :=
    funext fun z => (coords_cuff F i (u z)).symm
  rw [he,fderiv_comp x A.differentiableAt h,ContinuousLinearMap.fderiv]
  rfl

theorem twist_derivative (u : V → X₀) (i : Fin d₀) {x : V}
    (h : DifferentiableAt ℝ (coords F ∘ u) x) (γ : ℝ → V) (hγ : γ 0 = x)
    (hd : DifferentiableAt ℝ γ 0) (ht : ∀ᶠ t in 𝓝 0, Moves D i (u x) (u (γ t)) t) :
    fderiv ℝ (coords F ∘ u) x (deriv γ 0) = twist i := by
  have hs := (hγ.symm ▸ h : DifferentiableAt ℝ (coords F ∘ u) (γ 0))
  have hr' := hs.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd.hasDerivAt
  rw [hγ] at hr'
  have he : (coords F ∘ u) ∘ γ =ᶠ[𝓝 0] fun t => coords F (u x) + t • twist i :=
    ht.mono fun _ hm => hm.affine F
  have ht' : HasDerivAt (fun t : ℝ => coords F (u x) + t • twist i) (twist i) 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const (twist i)).const_add (coords F (u x)))
  exact hr'.unique (ht'.congr_of_eventuallyEq he)

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
