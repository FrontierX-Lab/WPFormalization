import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFullRadius

/-! Choose the branch radii before the clipping function, uniformly over the base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Fibre

open Tail SepTree.Cutting

open Metric

variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    {F : Projection (stableSystem hr) Q P} {C : StableMarkedCurveFamily k g n}


namespace System

open Deligne Deligne.Symbol Moving Moving.FibreIntegral Moving.FibreIntegral.Plane
variable {a b : ℕ} {S : System F C} {A : Cut C 3 a} {B : Cut C 2 b}
    {L : Labels S A} {M : Labels S B}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] {x : X}
    {u v : Fin S.size → X × ℂ → ℂ} (J : Tracks L x u) (K : Tracks M x v)
    {m : Fin S.size → X × ℂ → ℝ}

local notation "R" i => Disk.r (Disk.small (S.disk i))

open Relative

theorem Tracks.uniform (w : Fin S.size → X × ℂ → ℝ)
    (hm : ∀ i, Continuous (m i)) (ha : Apart A B)
    (hu : ∀ i z, z ∈ closedBall (0 : ℂ) (R i) → ContinuousAt (u i) (x, z))
    (hv : ∀ i z, z ∈ closedBall (0 : ℂ) (R i) → ContinuousAt (v i) (x, z))
    (hl : ∀ j, w (L.index j) =ᶠ[𝓝 (x, 0)] 1)
    (hk : ∀ j, w (M.index j) =ᶠ[𝓝 (x, 0)] 1)
    (hs : ∀ᶠ y in 𝓝 x, ∀ i, tsupport (restrict y (w i)) ⊆ ball (0 : ℂ) (R i)) :
    ∃ T : ℝ, 0 < T ∧ ∀ P : ℝ, 0 < P → P < T →
      ∃ b : ℝ, ∀ᶠ y in 𝓝 x, ∀ φ, Retains φ b → ∀ f : Fin S.size → ℂ → ℝ,
        (∀ i, Clipped (restrict y (w i)) (f i) φ (raw (m i) (u i) (v i)) y) →
        Shaped J K y P T (fun i => restrict y (w i)) (fun i => restrict y (m i)) f := by
  obtain ⟨r,hr,hr'⟩ := J.full_radius w hl
  obtain ⟨t,ht,ht'⟩ := K.full_radius w hk
  refine ⟨min r t,lt_min hr ht,?_⟩
  intro P hp hP
  obtain ⟨b,hb⟩ := J.shaped K hp hP hm ha hu hv
  refine ⟨b,?_⟩
  filter_upwards [hb,hr',ht',hs] with y hy hj hk' hs' φ hφ f hf
  exact hy φ hφ _ f hs'
    (fun j z hz => hj j z (closedBall_subset_closedBall (min_le_left _ _) hz))
    (fun j z hz => hk' j z (closedBall_subset_closedBall (min_le_right _ _) hz)) hf

end System

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
