import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanActionRank

/-! Actual twist paths from the generated coordinates and the inverse function theorem. -/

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


open Origin Observation
local notation "Slots" => Fin (2 * WP.dimension g n)
local notation "Z₀" => BorderedWP.toMarkedClass ∘ u


local notation "Z" => Model (WP.dimension g n) × Model (WP.dimension g n)
local notation "I₀" => Fin (WP.dimension g n)
local notation "Δ" => diagonalMap (WP.dimension g n)
variable {A : (Model (WP.dimension g n) × Model (WP.dimension g n)) → ℂ}
    {T : Fin (WP.dimension g n) → (Model (WP.dimension g n) × Model (WP.dimension g n)) → ℂ}
    {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P L}
    {θ : RealModel (WP.dimension g n) → Fin (pantsDimension g n) → ℝ}


def Aligned (m : V → X₀) (θ : V → L₀) (x : V) : Prop :=
  ∀ᶠ y in 𝓝 x, waist D (m y) = waist D (m x) →
    θ y - θ x = raw F (m y) - raw F (m x)

theorem phase_moves {y : V} {j : I₀} {t : ℝ}
    (ha : waist D (m y) = waist D (m x) → θ y - θ x = raw F (m y) - raw F (m x))
    (he : paired D m θ y = paired D m θ x + t • twist j) : Moves D j (m x) (m y) t := by
  have h₁ (k : I₀) : cuff D k (m y) = cuff D k (m x) := by
    rw [← paired_length m θ y,← paired_length m θ x,he,split_length,split_length,
      Pi.add_apply,Pi.smul_apply,← split_length g n (twist j) k,split_twist_left,
      smul_zero,add_zero]
  have h₂ (k : I₀) : θ y k = θ x k + if k = j then t else 0 := by
    have H (z : V) : θ z k = (split g n (paired D m θ z)).2 k := by
      rw [paired,MeasurableEquiv.apply_symm_apply]
    rw [H y,H x,he,split_twist,split_twist,Pi.add_apply,Pi.smul_apply,
      ← split_twist g n (twist j) k,split_twist_right]
    simp [smul_eq_mul]
  obtain ⟨w,hw,_⟩ := Moves.exists_unique F j (m x) t
  obtain ⟨_,h₃,h₄⟩ := Origin.moved F hw
  suffices hh : m y = w by rwa [hh]
  apply F.chart.injective
  apply Subtype.ext
  apply Prod.ext
  · funext k
    rw [chart_length F,chart_length F,h₁,h₃]
  funext k
  change raw F (m y) k = raw F w k
  have hk := congrFun (ha (funext h₁)) k
  rw [Pi.sub_apply,Pi.sub_apply,h₂] at hk
  rw [h₄]
  linarith

theorem phase_curve {f : V → V} (hf : ContDiffAt ℝ 1 f x)
    (hh : Function.Injective (fderiv ℝ f x)) (j : I₀) :
    ∃ γ : ℝ → V, γ 0 = x ∧ DifferentiableAt ℝ γ 0 ∧
      (∀ᶠ t in 𝓝 0, f (γ t) = f x + t • twist j) ∧
      fderiv ℝ f x (deriv γ 0) = twist j := by
  obtain ⟨b,hb,h₁,h₂⟩ := local_inverse_rank hf hh
  let r := Liouville.ray (f x) (twist j)
  have hr : r 0 = f x := ray_zero _ _
  have hd : HasDerivAt r (twist j) 0 := ray_derivative _ _ _
  have hb' : DifferentiableAt ℝ b (r 0) := by rw [hr]; exact hb.differentiableAt one_ne_zero
  let γ := b ∘ r
  have hγ : γ 0 = x := (congrArg b hr).trans h₁.self_of_nhds
  have hs : DifferentiableAt ℝ γ 0 := hb'.comp 0 hd.differentiableAt
  have ht : Tendsto r (𝓝 0) (𝓝 (f x)) := by rw [← hr]; exact hd.continuousAt.tendsto
  have he : f ∘ γ =ᶠ[𝓝 0] r := ht.eventually h₂
  refine ⟨γ,hγ,hs,he,?_⟩
  have hf' : DifferentiableAt ℝ f (γ 0) := by rw [hγ]; exact hf.differentiableAt one_ne_zero
  have hh' := hf'.hasFDerivAt.comp_hasDerivAt 0 hs.hasDerivAt
  rw [hγ] at hh'
  exact hh'.unique (hd.congr_of_eventuallyEq he)

theorem generated_hamiltonian (hx : x ∈ smoothOpen hr i) (hm : Represented m x)
    (hp : N.Positive i x) (h : Generated (N.value i) (measurements D m) T A x)
    (ha : Aligned F m (angles T) x) : N.Hamiltonian hr D i m x := by
  intro j
  obtain ⟨γ,hγ,hd,he,hv⟩ := phase_curve (phase_smooth F hm h) (phase_rank F hx hm hp h) j
  refine ⟨γ,1,hγ,hd,?_,one_mul _,fun v => ?_⟩
  · have ht := hd.continuousAt.tendsto
    rw [hγ] at ht
    filter_upwards [ht.eventually ha,he] with t ha' he'
    exact phase_moves F ha' he'
  rw [one_mul]
  exact phase_twist F hx hm h j hv v

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
