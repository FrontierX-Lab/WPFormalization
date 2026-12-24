import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodyLocal

/-! Recentring holomorphic disks in a degenerating proper family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric Topology

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody

variable {I : Type} {W X Y : Scheme.{0}}
local notation "k₀" => Spec (CommRingCat.of ℂ)
variable {U : Set ℂ}

namespace Panels

variable (A : Panels X) (p : X ⟶ k₀) [LocallyOfFiniteType p]
variable {F : I → ℂ → Point X} {B : ℝ}

local notation "family" => fun t : I × ℂ => F (Prod.fst t) (Prod.snd t)

theorem compact_uniform {L : Filter I} {R : I → ℂ → Prop} (hu : IsCompact U)
    (h : ∀ z ∈ U, ∀ᶠ t in L ×ˢ 𝓝 z, R t.1 t.2) :
    ∀ᶠ i in L, ∀ z ∈ U, R i z := by
  classical
  have hh z (hz : z ∈ U) :
      ∃ s : Set ℂ, s ∈ 𝓝 z ∧ ∀ᶠ i in L, ∀ w ∈ s, R i w := by
    obtain ⟨a,ha,b,hb,he⟩ := eventually_prod_iff.mp (h z hz)
    exact ⟨{w | b w},hb,ha.mono fun _ hi _ hw => he hi hw⟩
  choose! s hs ht using hh
  obtain ⟨t,h₁,h₂⟩ := hu.elim_nhds_subcover s hs
  have he : ∀ᶠ i in L, ∀ z ∈ t, ∀ w ∈ s z, R i w :=
    (eventually_all_finset _).mpr fun z hz => ht z (h₁ z hz)
  filter_upwards [he] with i hi w hw
  obtain ⟨z,hz,hw'⟩ := Set.mem_iUnion₂.mp (h₂ hw)
  exact hi z hz _ hw'

theorem escape {L : Filter I} [L.NeBot] {g : ℂ → Point X}
    (h : ∀ z, Converges (family) (L ×ˢ 𝓝 z) (g z))
    (he : ∀ᶠ i in L, ∀ j, ¬ ∀ w ∈ ball (0 : ℂ) 1, F i w ∈ A.region p j B)
    (hc : ∃ j, g 0 ∈ A.region p j B) :
    ∃ z, g z ≠ g 0 := by
  obtain ⟨j,hj⟩ := hc
  by_contra! hh
  have hs : ∀ᶠ i in L, ∀ w ∈ closedBall (0 : ℂ) 1, F i w ∈ A.region p j B := by
    apply compact_uniform (isCompact_closedBall _ _)
    intro z _
    exact (h z).region A p (show g z ∈ A.region p j B by rw [hh]; exact hj)
  obtain ⟨i,hi,hi'⟩ := (he.and hs).exists
  exact hi j (fun _ hw => hi' _ (ball_subset_closedBall hw))

end Panels

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody
