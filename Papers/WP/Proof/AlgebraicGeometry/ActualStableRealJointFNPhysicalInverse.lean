import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNEqualLengthReadout

/-! Recover a regular full chart from the equal-length displacement and the intrinsic lengths. -/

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
local notation "L₀" => (Fin (pantsDimension g n) → ℝ)

open scoped Manifold
namespace Origin

local notation "Test" => Set ((V → X₀) × V)

theorem paired_cuff_derivative (u : V → X₀) (θ : V → L₀) (i : Fin d₀) {x : V}
    (h : DifferentiableAt ℝ (paired D u θ) x) (v : V) :
    fderiv ℝ (cuff D i ∘ u) x v =
      (split g n (fderiv ℝ (paired D u θ) x v)).1 i := by
  let A : V →L[ℝ] ℝ := ContinuousLinearMap.proj (ordered d₀ (.inl i))
  have he : cuff D i ∘ u = A ∘ paired D u θ :=
    funext fun z => (paired_length u θ z i).symm
  rw [he,fderiv_comp x A.differentiableAt h,ContinuousLinearMap.fderiv]
  rfl

theorem paired_equations (N : Scalar hr L) (i : Idx) (u : V → X₀) (x : V)
    (h : N.Hamiltonian hr D i u x) (θ : V → L₀)
    (he : ∀ᶠ z in 𝓝 x, logs D (u x) = logs D (u z) →
      θ z = raw F (u z) - raw F (u x))
    (hf : ContDiffAt ℝ 1 (paired D u θ) x) : N.TwistEquations i x (paired D u θ) := by
  have hd := hf.differentiableAt one_ne_zero
  refine ⟨hf,fun j => ?_⟩
  obtain ⟨γ,s,hγ,hγ',ht,hs,hc⟩ := h j
  refine ⟨deriv γ 0,s,hs,?_,fun v => by rw [hc,paired_cuff_derivative u θ j hd]⟩
  have hh := (hγ.symm ▸ hd : DifferentiableAt ℝ (paired D u θ) (γ 0))
  have hr' := hh.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ'.hasDerivAt
  rw [hγ] at hr'
  have hv := hγ'.continuousAt.tendsto
  rw [hγ] at hv
  have he' : paired D u θ ∘ γ =ᶠ[𝓝 0] fun t => paired D u θ x + t • twist j :=
    (ht.and (hv.eventually he)).mono fun _ hm => paired_twist F u θ x he j hm.1 hm.2
  have ht' : HasDerivAt (fun t : ℝ => paired D u θ x + t • twist j) (twist j) 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const (twist j)).const_add (paired D u θ x))
  exact hr'.unique (ht'.congr_of_eventuallyEq he')

theorem paired_inverse (N : Scalar hr L) (i : Idx) (u : V → X₀) (x : V)
    (hx : x ∈ smoothOpen hr i) (hp : N.Positive i x) (h : N.Hamiltonian hr D i u x)
    (S : Test) (hrd : Readout F S) (hs : SmoothLengths D S) (hu : (u, x) ∈ S) :
    ∃ (θ : V → L₀) (ψ : V → V), ψ (paired D u θ x) = x ∧
      ContDiffAt ℝ 1 ψ (paired D u θ x) ∧
      ∀ᶠ y in 𝓝 (paired D u θ x), paired D u θ (ψ y) = y := by
  obtain ⟨φ,hφ,he⟩ := hrd u x hu u x hu rfl
  let θ := fun z => φ (x,z)
  have ht : ContDiffAt ℝ 1 (fun z : V => (x,z)) x :=
    contDiffAt_const.prodMk contDiffAt_id
  have hf := paired_regular u θ x (hs u x hu) (hφ.comp x ht)
  have hc := paired_equations hr F N i u x h θ (ht.continuousAt.eventually he) hf
  obtain ⟨A,hA,_⟩ := N.regular i hx _ hp hc
  exact ⟨θ,hf.localInverse hA.hasFDerivAt one_ne_zero,
    hf.localInverse_apply_image hA.hasFDerivAt one_ne_zero,
    hf.to_localInverse hA.hasFDerivAt one_ne_zero,hA.eventually_right_inverse⟩

end Origin

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
