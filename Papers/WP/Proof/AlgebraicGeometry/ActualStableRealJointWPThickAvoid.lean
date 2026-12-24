import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickRelative

/-! Retained marks are avoided in one fixed product neighborhood of the distinguished section. -/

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

open Tail SepTree.Cutting Metric

variable {P : Pieces Y d} {j : Index Y} {x : Model d}
    (hx : x ∈ (P j).coordinates.domain)

namespace MarkDisk

local notation "pr" => PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (P.family j)))
local notation "mark" => PointedPrestableFamily.marks
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (P.family j)))
local notation "coords" => FramedChart.coordinates (P j)
local notation "base" => StableMarkedFamilyOver.family (P.family j)


open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open Deligne Deligne.Sections


local notation "ε" => actualMarkedOpenEvaluation
variable {X T D : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {M : Scheme.{0}} [IsAffine M] {x₀ : X} {a : X → Point M}

theorem neighborhood (ha : AnalyticPoints a x₀) {W : M.Opens}
    (h : ⊤ ≤ a x₀ ⁻¹ᵁ W) (v : Γ(M, W)) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ x in 𝓝 x₀, ∃ h : ⊤ ≤ a x ⁻¹ᵁ W,
      Complex.normSq (ε (a x) W h v) ≤ b := by
  have hm : Set.range (a x₀) ⊆ Set.range W.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨t,rfl⟩
    exact h (show t ∈ (⊤ : (k).Opens) from trivial)
  let s := IsOpenImmersion.lift W.ι (a x₀) hm
  have hp : PointLimit a (𝓝 x₀) (a x₀) := fun t =>
    ((show RegularNear _ _ from ha).self_of_nhds t).continuousAt.tendsto
  obtain ⟨u,hu,hv⟩ := hp.open_lift W.ι (show s ≫ W.ι = a x₀ from
    IsOpenImmersion.lift_fac _ _ _)
  let c := Complex.normSq (complexPointEval s (W.topIso.inv v))
  have hc := (Complex.continuous_normSq.continuousAt.tendsto.comp
    (hu (W.topIso.inv v))).eventually (gt_mem_nhds (show c < c + 1 by linarith))
  have hc₀ : 0 ≤ c := Complex.normSq_nonneg _
  refine ⟨c + 1, by linarith,?_⟩
  filter_upwards [hc,hv] with x hx he
  have ht : ⊤ ≤ a x ⁻¹ᵁ W := by rw [← he]; simp
  refine ⟨ht,?_⟩
  rw [actualMarkedOpenEvaluation_factorization _ _ ht _ he]
  exact le_of_lt hx

theorem avoids (ha : AnalyticPoints a x₀) {S B : Scheme.{0}} (u : M ⟶ S)
    (σ : B ⟶ S) [IsClosedImmersion σ]
    (h : Disjoint (Set.range (a x₀ ≫ u)) (Set.range σ)) :
    ∀ᶠ x in 𝓝 x₀, ∀ p : Point B, a x ≫ u ≠ p ≫ σ := by
  let W : S.Opens := ⟨(Set.range σ)ᶜ,σ.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have hs : ⊤ ≤ a x₀ ⁻¹ᵁ u ⁻¹ᵁ W := by
    intro t _
    exact Set.disjoint_left.mp h ⟨t,rfl⟩
  obtain ⟨_,_,ht⟩ := neighborhood ha hs 0
  filter_upwards [ht] with x hx p hp
  have h₁ : ⊤ ≤ (a x ≫ u) ⁻¹ᵁ W := hx.choose
  rw [hp] at h₁
  exact h₁ (show IsLocalRing.closedPoint ℂ ∈ (⊤ : (k).Opens) from trivial) ⟨_,rfl⟩

end MarkDisk

end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
