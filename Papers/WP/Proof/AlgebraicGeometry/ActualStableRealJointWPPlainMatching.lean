import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPPlainComponents

/-! Recover stable curves from their smooth unmarked parts up to the finite gluing choices. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable

open ComplexEtale WP.Topology
local notation "k₀" => Spec (CommRingCat.of ℂ)
local notation "o" => IsLocalRing.closedPoint ℂ
variable {g n : ℕ}

variable {C D : Physical.Object g n} {m k : ℕ}
attribute [local instance] PlainPiece.smooth

namespace PlainSplit

variable (A : PlainSplit C m) (B : PlainSplit D k)

theorem index_project (e : Plain C → Plain D) (he : MapsPlots e) (j : Fin (m + 1))
    (x : (A.piece j).Core) :
    B.index (e ((A.piece j).project x)) = A.imageIndex B e j := by
  rw [← A.image_eq B e he,A.label]

theorem piece_lift (e : Plain C → Plain D) (he : MapsPlots e) (j : Fin (m + 1))
    (i : Fin (k + 1)) (hi : A.imageIndex B e j = i) :
    ∃ f : (A.piece j).Core → (B.piece i).Core,
      (∀ x, (B.piece i).project (f x) = e ((A.piece j).project x)) ∧
      ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (fun x => (f x).val) := by
  have hl (x : (A.piece j).Core) :
      ∃ y : (B.piece i).Core, (B.piece i).project y = e ((A.piece j).project x) := by
    rw [← hi,← A.index_project B e he j x]
    exact B.cover _
  choose f hf using hl
  refine ⟨f,hf,disk_test (A.piece j).stable _ ?_⟩
  intro a z ha
  apply B.lift i (f ∘ a)
  simp only [Function.comp_apply,hf]
  exact he ((A.piece j).project ∘ a) z ((A.piece j).project_plot ha)

theorem pieces_match (e : Plain C ≃ Plain D) (he : MapsPlots e) (hf : MapsPlots e.symm)
    (j : Fin (m + 1)) (i : Fin (k + 1)) (hi : A.imageIndex B e j = i) :
    ∃ E : (A.piece j).Core ≃ₜ (B.piece i).Core,
      ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (fun x => (E x).val) ∧
      ∀ x, (B.piece i).project (E x) = e ((A.piece j).project x) := by
  have hj : B.imageIndex A e.symm i = j := hi ▸ A.image_left B e he hf j
  obtain ⟨u,hu,h₁⟩ := A.piece_lift B e he j i hi
  obtain ⟨v,hv,h₂⟩ := B.piece_lift A e.symm hf i j hj
  have h₃ : Function.LeftInverse v u := by
    intro x
    apply A.inj j
    rw [hv,hu,e.symm_apply_apply]
  have h₄ : Function.RightInverse v u := by
    intro x
    apply B.inj i
    rw [hu,hv,e.apply_symm_apply]
  exact ⟨⟨⟨u,v,h₃,h₄⟩,_root_.Topology.IsInducing.subtypeVal.continuous_iff.mpr h₁.continuous,
    _root_.Topology.IsInducing.subtypeVal.continuous_iff.mpr h₂.continuous⟩,h₁,hu⟩

end PlainSplit

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable
