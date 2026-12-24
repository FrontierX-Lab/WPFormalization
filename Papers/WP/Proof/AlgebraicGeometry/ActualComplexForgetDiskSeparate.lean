import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskChange
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskLimit

/-! Separating a point from compact subsets of neighbouring disks. -/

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

namespace Disk

variable {X : Scheme.{0}} {p : X ⟶ k} (D E : Disk p)

theorem avoid [IsSeparated p] {x : ℂ} (hx : x ∈ closedBall (0 : ℂ) D.r)
    {K : Set ℂ} (hk : IsCompact K) (hle : K ⊆ closedBall (0 : ℂ) E.r)
    (h : ∀ y ∈ K, D.point x ≠ E.point y) :
    ∀ᶠ z in 𝓝 x, ∀ y ∈ K, D.point z ≠ E.point y := by
  classical
  apply le_principal_iff.mp
  apply le_iff_ultrafilter.mpr
  intro l hl
  apply le_principal_iff.mpr
  by_contra hn
  have hh := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp hn)
  simp only [not_forall,not_not] at hh
  let b (z : ℂ) := Classical.epsilon (fun t => t ∈ K ∧ D.point z = E.point t)
  have hb : ∀ᶠ z in (l : Filter ℂ), b z ∈ K ∧ D.point z = E.point (b z) :=
    hh.mono fun z he => Classical.epsilon_spec (show ∃ t, t ∈ K ∧ D.point z = E.point t by
      obtain ⟨t,ht,ht'⟩ := he
      exact ⟨t,ht,ht'⟩)
  obtain ⟨t,ht,ht'⟩ := ultralimit_of_mem (f := b) hk (hb.mono fun _ h => h.1)
  have h₀ : Tendsto id l (𝓝 x) := tendsto_id.mono_left hl
  exact h t ht (D.same_limit E hx (hle ht) h₀ ht' (hb.mono fun _ h => h.2))

end Disk


end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
