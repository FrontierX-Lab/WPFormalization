import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualStableSelectedRelabel

/-! The chart test after restricting or reordering sections. -/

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

namespace Submersion

def Chart (A : Family g n) : Prop :=
  ∀ X : Family g n, ∃ (W : Scheme.{0})
    (C : MarkedChartSpan X.ground A.ground X.family A.family W), C.Universal ∧ Etale C.left

theorem chart (P : Pieces Y d) (hY : chartAtlas Y) (i : Index Y) : Chart (P.family i) := by
  intro X
  obtain ⟨Z, C, hu, ht, _⟩ := hY X
  let _ := (P i).immersion
  let _ := ht i.1
  refine ⟨_, (C i.1).restrictRight (P i).j, (C i.1).restrictRight_universal _ (hu i.1), ?_⟩
  change Etale (pullback.fst (C i.1).right (P i).j ≫ (C i.1).left)
  infer_instance

variable {A : Family g n}

theorem Chart.etale (h : Chart A) (X : Family g n) {W : Scheme.{0}}
    (C : MarkedChartSpan X.ground A.ground X.family A.family W)
    (hc : C.Universal) : Etale C.left := by
  obtain ⟨_,E,he,ht⟩ := h X
  obtain ⟨e, hl, _⟩ := C.exists_iso E hc he
  rw [← hl]
  infer_instance

theorem Chart.relabel (h : Chart A) (σ : Equiv.Perm (Fin n)) :
    Chart (SelectedChart.relabel A σ) := by
  intro X
  obtain ⟨_,E,he,ht⟩ := h (SelectedChart.relabel X σ.symm)
  exact ⟨_, SelectedChart.relabelSpan σ E, SelectedChart.universal_relabelSpan σ E he, ht⟩

variable (A) {U : Scheme.{0}} (u : U ⟶ A.base) [IsOpenImmersion u]

def restrict : Family g n :=
  ⟨U,LocallyOfFiniteType.isLocallyNoetherian u,u ≫ A.ground,cartesianStableFamily A.family u⟩

variable {A} in
theorem Chart.restrict (h : Chart A) : Chart (Submersion.restrict A u) := by
  intro X
  obtain ⟨_,E,he,ht⟩ := h X
  refine ⟨_, E.restrictRight u, E.restrictRight_universal _ he, ?_⟩
  change Etale (pullback.fst E.right u ≫ E.left)
  infer_instance

end Submersion

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
