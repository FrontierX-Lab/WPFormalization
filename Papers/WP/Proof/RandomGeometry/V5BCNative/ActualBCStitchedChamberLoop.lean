import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBCProjectedChamberArc

/-! The actual fold mates of two disjoint clipped arcs close a simple
projected loop with exactly the original two-fold deck monodromy. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open Set
open scoped MatrixGroups UpperHalfPlane unitInterval

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common OpeningHead WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation
open WP.External.ShortLoopStraighteningGeometry

variable (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
variable (v : Vertex (.inl t.val))

local notation "D" => R.geometry.atlas
local notation "Γ" => actualGroup R.geometry.atlas R.geometry.holonomy
local notation "C" => (fun z : ℍ => (D).chart v • z) ⁻¹' bcFiniteDevelopedClosedTiles t R
local notation "W" => (fun z : ℍ => (D).chart v • z) ⁻¹' bcFiniteDevelopedFolds t R
local notation "π" => bcProjectFiniteChart t R v

private theorem bc_projected_arc_injective_from_candidates
    {r l r' l' : ℍ} {M N : Set ℍ}
    (F : BCClippedAxisArc C W M r l) (hDis : Disjoint M N)
    (hr' : r' ∈ N) (hl' : l' ∈ N)
    (hCand : ∀ s : unitInterval, ∀ z ∈ C, π z = π (F.path s) →
      z = F.path s ∨ (s = 0 ∧ z = r') ∨ (s = 1 ∧ z = l')) :
    Function.Injective (π ∘ F.path) := by
  intro s u h
  rcases hCand u (F.path s) (F.chamber s) h with h | ⟨_,h⟩ | ⟨_,h⟩
  · exact F.injective h
  · exact (disjoint_left.mp hDis (F.axis s) (h.symm ▸ hr')).elim
  · exact (disjoint_left.mp hDis (F.axis s) (h.symm ▸ hl')).elim

/-- The loop in the original quotient has a lift ending at the product
of the two literal deck elements applied to its initial point. -/
theorem actual_bc_stitch_clipped_chamber_arcs {r l r' l' : ℍ} {M N : Set ℍ}
    (F : BCClippedAxisArc C W M r l) (G : BCClippedAxisArc C W N r' l')
    (hDis : Disjoint M N) (a b : Deck Γ)
    (hM₀ : (b : PSL2) • ((D).chart v • r) = (D).chart v • r')
    (hM₁ : (a : PSL2) • ((D).chart v • l') = (D).chart v • l)
    (hR : ∀ z ∈ C, π z = π r → z = r ∨ z = r')
    (hL : ∀ z ∈ C, π z = π l → z = l ∨ z = l')
    (hR' : ∀ z ∈ C, π z = π r' → z = r' ∨ z = r)
    (hL' : ∀ z ∈ C, π z = π l' → z = l' ∨ z = l) :
    ∃ f : ClosedLoop (OrbitSurface Γ), f.Simple ∧
      ∃ Z : ContinuousMap unitInterval ℍ,
        (∀ s, projection Γ (Z s) = f.map s) ∧
        Z 1 = (a * b : Deck Γ) • Z 0 := by
  have hFC (s : unitInterval) (z : ℍ) (hC : z ∈ C) (h : π z = π (F.path s)) :
      z = F.path s ∨ (s = 0 ∧ z = r') ∨ (s = 1 ∧ z = l') :=
    actual_bc_projected_clipped_arc_candidates t R v F hR hL s z hC h
  have hGC (s : unitInterval) (z : ℍ) (hC : z ∈ C) (h : π z = π (G.path s)) :
      z = G.path s ∨ (s = 0 ∧ z = r) ∨ (s = 1 ∧ z = l) :=
    actual_bc_projected_clipped_arc_candidates t R v G hR' hL' s z hC h
  have hFM : r ∈ M ∧ l ∈ M := ⟨F.path.source ▸ F.axis 0,F.path.target ▸ F.axis 1⟩
  have hGN : r' ∈ N ∧ l' ∈ N := ⟨G.path.source ▸ G.axis 0,G.path.target ▸ G.axis 1⟩
  have hFi := bc_projected_arc_injective_from_candidates t R v F hDis hGN.1 hGN.2 hFC
  have hGi := bc_projected_arc_injective_from_candidates t R v G hDis.symm hFM.1 hFM.2 hGC
  have hMeet (s u : unitInterval) (h : π (F.path s) = π (G.path u)) :
      (s = 0 ∧ u = 0) ∨ (s = 1 ∧ u = 1) := by
    rcases hFC s (G.path u) (G.chamber u) h.symm with h | ⟨hs,h⟩ | ⟨hs,h⟩
    · exact (disjoint_left.mp hDis (F.axis s) (h ▸ G.axis u)).elim
    · exact Or.inl ⟨hs,G.injective (h.trans G.path.source.symm)⟩
    · exact Or.inr ⟨hs,G.injective (h.trans G.path.target.symm)⟩
  have hr : π r = π r' := (projection_eq_iff Γ _ _).mpr ⟨b,hM₀⟩
  have hl : π l = π l' := ((projection_eq_iff Γ _ _).mpr ⟨a,hM₁⟩).symm
  let P := F.path.map (bc_project_finite_chart_continuous t R v)
  let Q := (G.path.map (bc_project_finite_chart_continuous t R v)).cast hr hl
  obtain ⟨f,hf,hSimple⟩ := bc_two_arcs_form_simple_closed_loop P Q hFi hGi hMeet
  let e := (D).chart v
  have hE : Continuous (fun z : ℍ => e • z) := continuous_const_smul _
  have hA : Continuous (fun z : ℍ => (a : PSL2) • (e • z)) := (continuous_const_smul _).comp hE
  let PF := F.path.map hE
  let QG := (G.path.symm.map hA).cast hM₁.symm rfl
  let Z := PF.trans QG
  refine ⟨f,hSimple,Z.toContinuousMap,?_,?_⟩
  · intro s
    rw [hf]
    change projection Γ ((PF.trans QG) s) = (P.trans Q.symm) s
    rw [Path.trans_apply,Path.trans_apply]
    split_ifs
    · rfl
    · change projection Γ ((a : PSL2) • (e • G.path.symm _)) =
        projection Γ (e • G.path.symm _)
      exact projection_smul Γ a _
  · change (PF.trans QG) 1 = (a * b : Deck Γ) • (PF.trans QG) 0
    rw [Path.target,Path.source]
    rw [←hM₀,mul_smul]
    rfl

end WP.V5.Brownian.BC.FiniteForestGeometry
