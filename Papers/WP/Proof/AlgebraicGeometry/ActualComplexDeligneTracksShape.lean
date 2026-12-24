import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneSignedTracks

/-! One scalar cutoff works on every numerator, denominator and ordinary disk at the same time. -/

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

theorem Tracks.shaped {P T : ℝ} (hp : 0 < P) (ht : P < T)
    (hm : ∀ i, Continuous (m i)) (ha : Apart A B)
    (hu : ∀ i z, z ∈ closedBall (0 : ℂ) (R i) → ContinuousAt (u i) (x, z))
    (hv : ∀ i z, z ∈ closedBall (0 : ℂ) (R i) → ContinuousAt (v i) (x, z)) :
    ∃ b : ℝ, ∀ᶠ y in 𝓝 x, ∀ φ, Retains φ b → ∀ w f : Fin S.size → ℂ → ℝ,
      (∀ i, tsupport (w i) ⊆ ball (0 : ℂ) (R i)) →
      (∀ j, ∀ z ∈ closedBall (J.root j y) T, w (L.index j) =ᶠ[𝓝 z] 1) →
      (∀ j, ∀ z ∈ closedBall (K.root j y) T, w (M.index j) =ᶠ[𝓝 z] 1) →
      (∀ i, Clipped (w i) (f i) φ (raw (m i) (u i) (v i)) y) →
      Shaped J K y P T w (fun i => Relative.restrict y (m i)) f := by
  have hd := Labels.apart (L := L) (M := M) ha
  have hj : ∃ b : ℝ, ∀ᶠ y in 𝓝 x, ∀ φ, Retains φ b → ∀ j, ∀ w f : ℂ → ℝ,
      tsupport w ⊆ ball (0 : ℂ) (R (L.index j)) →
      (∀ z ∈ closedBall (J.root j y) T, w =ᶠ[𝓝 z] 1) →
      Clipped w f φ (raw (m (L.index j)) (u (L.index j)) (v (L.index j))) y →
      Branch true w (Relative.restrict y (m (L.index j))) f (J.root j y) P T := by
    apply finite_cutoffs
    intro j
    have hn := Set.disjoint_left.mp hd (Set.mem_range_self j)
    obtain ⟨b,hb⟩ := branch_near hp ht (hm _) (J.analytic j).continuousAt (J.origin j)
      (hu _) (hv _) (J.unit j) (K.outside _ hn) (J.positive (v := v) j)
    exact ⟨b,hb.mono fun _ hy φ hφ w f => hy w f φ hφ⟩
  have hk : ∃ b : ℝ, ∀ᶠ y in 𝓝 x, ∀ φ, Retains φ b → ∀ j, ∀ w f : ℂ → ℝ,
      tsupport w ⊆ ball (0 : ℂ) (R (M.index j)) →
      (∀ z ∈ closedBall (K.root j y) T, w =ᶠ[𝓝 z] 1) →
      Clipped w f φ (raw (m (M.index j)) (u (M.index j)) (v (M.index j))) y →
      Branch false w (Relative.restrict y (m (M.index j))) f (K.root j y) P T := by
    apply finite_cutoffs
    intro j
    have hn := Set.disjoint_left.mp hd.symm (Set.mem_range_self j)
    obtain ⟨b,hb⟩ := branch_near hp ht (hm _) (K.analytic j).continuousAt (K.origin j)
      (hu _) (hv _) (J.outside _ hn) (K.unit j) (K.negative (u := u) j)
    exact ⟨b,hb.mono fun _ hy φ hφ w f => hy w f φ hφ⟩
  have hi : ∃ b : ℝ, ∀ᶠ y in 𝓝 x, ∀ φ, Retains φ b → ∀ i,
      i ∉ Set.range L.index → i ∉ Set.range M.index → ∀ w f : ℂ → ℝ,
      tsupport w ⊆ ball (0 : ℂ) (R i) → Clipped w f φ (raw (m i) (u i) (v i)) y →
      ∀ z ∈ tsupport w, ReadsUnit (Relative.restrict y (m i)) f z := by
    apply finite_cutoffs
    intro i
    by_cases h : i ∈ Set.range L.index ∨ i ∈ Set.range M.index
    · exact ⟨0,Eventually.of_forall fun _ _ _ h₁ h₂ => (h.elim h₁ h₂).elim⟩
    obtain ⟨h₁,h₂⟩ := not_or.mp h
    obtain ⟨b,hb⟩ := unit_near (hm i) (J.outside i h₁) (K.outside i h₂)
    exact ⟨b,hb.mono fun _ hy φ hφ _ _ w f => hy w f φ hφ⟩
  obtain ⟨b₁,h₁⟩ := hj
  obtain ⟨b₂,h₂⟩ := hk
  obtain ⟨b₃,h₃⟩ := hi
  refine ⟨max (max b₁ b₂) b₃,?_⟩
  filter_upwards [h₁,h₂,h₃] with y h₁' h₂' h₃' φ hφ w f hw hj' hk' hf
  exact ⟨fun j => h₁' φ (hφ.mono (by grind)) j _ _ (hw _) (hj' j) (hf _),
    fun j => h₂' φ (hφ.mono (by grind)) j _ _ (hw _) (hk' j) (hf _),
    fun i hν hμ => h₃' φ (hφ.mono (le_max_right _ _)) i hν hμ _ _ (hw _) (hf _)⟩

end System

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
