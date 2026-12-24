import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanActionCurve

/-! The generated scalar pairs with an actual twist by the complete relative surface integral. -/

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


variable {j : Fin (WP.dimension g n)}

theorem regular_curve {f : V → V} {γ : ℝ → V} (hf : ContDiffAt ℝ 1 f x)
    (hh : Function.Injective (fderiv ℝ f x)) (hγ : γ 0 = x)
    (hc : ContinuousAt γ 0) (he : ∀ᶠ t in 𝓝 0, f (γ t) = f x + t • twist j) :
    ContDiffAt ℝ 1 γ 0 := by
  obtain ⟨b,hb,h₁,_⟩ := local_inverse_rank hf hh
  let r := Liouville.ray (f x) (twist j)
  have hr : r 0 = f x := ray_zero _ _
  have hs : ContDiffAt ℝ 1 r 0 := by unfold r Liouville.ray; fun_prop
  have hb' : ContDiffAt ℝ 1 b (r 0) := by rw [hr]; exact hb
  apply (hb'.comp 0 hs).congr_of_eventuallyEq
  have ht := hc.tendsto
  rw [hγ] at ht
  filter_upwards [ht.eventually h₁,he] with t h₁' he'
  rw [he'] at h₁'
  exact h₁'.symm

theorem moving_twist (hu : Regular u x) {γ : ℝ → V}
    (hγ : γ 0 = x) (hd : ContDiffAt ℝ 1 γ 0)
    (hc : ∀ᶠ t in 𝓝 0, Moves D j (toMarkedClass (u x)) (toMarkedClass (u (γ t))) t) :
    ∃ M, velocity hu (deriv γ 0) = Goldman.tangent F (u x) j + cob (u x) M := by
  obtain ⟨Q⟩ := pair_nonempty F j
  have he : Holonomy.turn F (u x) j 0 = (u ∘ γ) 0 := by
    rw [Function.comp_apply,hγ,turn_zero]
  have hh : ∀ᶠ t in 𝓝 0, toMarkedClass (Holonomy.turn F (u x) j t) =
      toMarkedClass ((u ∘ γ) t) := by
    filter_upwards [hc] with t ht
    exact (Moves.exists_unique F j _ t).unique (turn_moves F _ _ _) ht
  obtain ⟨M,hM⟩ := compare_velocities Q (turn_regular F _ j) (hu.comp hd hγ)
    (tangent_along F _ j) (velocity_along hu γ hγ (hd.differentiableAt one_ne_zero).hasDerivAt)
    he hh
  rw [turn_zero] at hM
  exact ⟨M,hM⟩

theorem paired_motion (hu : Regular u x) {w : V}
    (hm : ∃ M, velocity hu w = Goldman.tangent F (u x) j + cob (u x) M)
    (R : Cut D j) (v : V) {I K : Word → Square → Mat}
    (hi : Caps (u x) (velocity hu v) R (segment (velocity hu v)) I)
    (hk : Caps (u x) (velocity hu w) R (segment (velocity hu w)) K) :
    capped R (simplex (u x) (velocity hu v)) (simplex (u x) (velocity hu w)) I K =
      fderiv ℝ (cuff D j ∘ (Z₀)) x v := by
  have hv := velocity_cocycle hu v
  have hw := velocity_cocycle hu w
  obtain ⟨hy,hq⟩ := capped_pairing R (straight hv) (straight hw) hi hk
  have hx := (capped_pairing R (straight hw) (straight hv) hk hi).1
  obtain ⟨M,hM⟩ := hm
  obtain ⟨U,_,hU⟩ := hu.axis F j
  rw [hq,hM]
  rw [hM] at hy
  rw [contraction F R hv hx _ hU.self_of_nhds M hy,velocity_cuff F hu v _ _ hU.self_of_nhds]

theorem generated_motion (hx : x ∈ smoothOpen hr i) (hm : Represented m x)
    (hp : N.Positive i x) (h : Generated (N.value i) (measurements D m) T A x)
    (ha : Aligned F m (angles T) x) (j : I₀) :
    ∃ γ : ℝ → V, γ 0 = x ∧ ContDiffAt ℝ 1 γ 0 ∧
      (∀ᶠ t in 𝓝 0, Moves D j (m x) (m (γ t)) t) ∧
      ∀ v, N.levi i x v (deriv γ 0) = fderiv ℝ (cuff D j ∘ m) x v := by
  have hf := phase_smooth F hm h
  have hh := phase_rank F hx hm hp h
  obtain ⟨γ,hγ,hd,he,hv⟩ := phase_curve hf hh j
  have hs := regular_curve hf hh hγ hd.continuousAt he
  have hc : ∀ᶠ t in 𝓝 0, Moves D j (m x) (m (γ t)) t := by
    have ht := hd.continuousAt.tendsto
    rw [hγ] at ht
    filter_upwards [ht.eventually ha,he] with t ha' he'
    exact phase_moves F ha' he'
  exact ⟨γ,hγ,hs,hc,phase_twist F hx hm h j hv⟩

theorem relative_generated (hx : x ∈ smoothOpen hr i) (hu : Regular u x) (hp : N.Positive i x)
    (h : Generated (N.value i) (measurements D (Z₀)) T A x)
    (ha : Aligned F (Z₀) (angles T) x) (j : I₀) :
    ∃ γ : ℝ → V, γ 0 = x ∧ ContDiffAt ℝ 1 γ 0 ∧
      (∀ᶠ t in 𝓝 0, Moves D j (toMarkedClass (u x)) (toMarkedClass (u (γ t))) t) ∧
      ∀ (R : Cut D j), (∀ g ∈ ends R, Peripheral P g) → ∀ v,
        let w := deriv γ 0
        ∃ I K, Caps (u x) (velocity hu v) R (segment (velocity hu v)) I ∧
          Caps (u x) (velocity hu w) R (segment (velocity hu w)) K ∧
          N.levi i x v w =
            capped R (simplex (u x) (velocity hu v)) (simplex (u x) (velocity hu w)) I K := by
  obtain ⟨γ,hγ,hs,hc,hv⟩ := generated_motion F hx (represented_raw hu) hp h ha j
  refine ⟨γ,hγ,hs,hc,fun R he' v => ?_⟩
  obtain ⟨I,hi⟩ := peripheral_caps hu R he' v
  obtain ⟨K,hk⟩ := peripheral_caps hu R he' (deriv γ 0)
  exact ⟨I,K,hi,hk,(hv v).trans
    (paired_motion F hu (moving_twist F (j := j) hu hγ hs hc) R v hi hk).symm⟩

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
