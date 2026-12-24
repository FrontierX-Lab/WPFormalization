import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingGeometricSewing

/-! Orbit integration and the volume recursion from geometric sewing at one representative. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading

open WP.External MeasureTheory WP.V5.GenuineChildCut Filter
open scoped _root_.Topology
variable {g n : ℕ}
open Real
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.WPSource
open WP.V5.BoundaryRelabelProposal
open scoped ENNReal
open Function Set

open WP.Geometry.HyperbolicGaps.Normal WP.V5.Stage1.CoherentLift
namespace Fixed
open WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.Statements






open scoped UpperHalfPlane
variable {S : Fixed}

variable {E : Type} [MeasurableSpace E] {μ : Measure E} {r : ℕ}


variable {m : ℕ} {Z : Fin m → Fixed} {D : MulticurveCutData n r}

variable {V : LengthView μ r} {w : S.Words} {pr : ℝ × ℝ → E}

theorem Geometric.orbit_integral [SFinite μ] {Y : E → Description}
    (h : Geometric S V Y w pr) (hp : Measurable pr)
    (ha : Actual (S := S) (MulAction.stabilizer S.G w))
    {q : E → ℝ≥0∞} (hq : Measurable q) (σ : S.Q → S.X) (hσ : Measurable σ)
    (hr : RightInverse σ S.proj) :
    (∫⁻ y, ∑' v : S.G ⧸ MulAction.stabilizer S.G w,
      q (pr (readWords (S := S) (σ y) (v.out • w))) ∂S.ν) =
        ∫⁻ t, q t * (Y t).content ∂μ := by
  obtain ⟨A⟩ := h.placement
  let U := A.cut hp ha
  have hh : Presented S μ Y q (U.series q) := Or.inl ⟨U,rfl⟩
  rw [← (hh.integral hq σ hσ hr).2.2]
  apply lintegral_congr_ae
  filter_upwards with y
  unfold Cut.series
  exact tsum_congr fun v => congrArg (fun x => q (pr x))
    (readWords_move (S := S) (σ y) v.out w).symm

section Types
variable (hS : ∀ i, 0 < S.L i) (hd : 0 < pantsDimension S.g S.n)
    (i : Fin S.n) (σ : S.Reps) {L : List ℝ}
local notation "D" => census hS hd i σ

structure RootCuts (B : BoundaryList S i L) where
  exits : ∀ e f : (D).Edge, (D).destination e = (D).destination f →
    ∃ u : S.G, u • (D).edgeCode e = (D).edgeCode f
  outer : ∀ j, ∃ e, (D).destination e = (B.get j).val ∧
    Geometric S LengthView.one (exterior S.g j.val L) ((D).edgeCode e) Prod.snd
  kind : (D).Bend → Kind S.g L
  returns : ∀ e f, kind e = kind f ↔ ∃ u : S.G, u • (D).bendCode e = (D).bendCode f
  inner : ∀ k : Kind S.g L, (vacant (kindData S.g L k) ∧ ∀ e, kind e ≠ k) ∨
    ∃ e, kind e = k ∧ Geometric S LengthView.two (kindData S.g L k) ((D).bendCode e) id

theorem RootCuts.places {hS hd i σ} {B : BoundaryList S i L}
    (K : RootCuts hS hd i σ B) : HasPlacements S hS hd i L B := by
  refine ⟨σ,⟨⟨K.exits,?_⟩⟩,⟨⟨K.kind,K.returns,?_⟩⟩⟩
  · intro j
    obtain ⟨e,he,h⟩ := K.outer j
    exact ⟨e,he,h.placement⟩
  intro j
  rcases K.inner j with h|⟨e,he,h⟩
  · exact Or.inl h
  exact Or.inr ⟨e,he,h.placement⟩

end Types
end Fixed

def GeometricSewing : Prop :=
  ∀ (g : ℕ) (hg : 2 ≤ g) (x : ℝ) (L : List ℝ), L.length + 1 ≤ 3 * g - 3 →
    ∀ (hx : 0 < x) (hL : ∀ t ∈ L, 0 < t), ∃ σ : (surface g hg x hx L hL).Reps,
      Nonempty (Fixed.RootCuts (surface_positive g hg x hx L hL)
        (surface_dimension g hg x hx L hL) ⟨0, by simp [surface]⟩ σ (tailBoundary g hg x hx L hL))

theorem GeometricSewing.placed (h : GeometricSewing) : PlacedGeometry := by
  intro g hg x L hl hx hL
  obtain ⟨σ,⟨K⟩⟩ := h g hg x L hl hx hL
  exact K.places

theorem GeometricSewing.length (h : GeometricSewing) : LengthRecursion := h.placed.length

theorem GeometricSewing.sorted (h : GeometricSewing) (a : PhysicalApproximation) : SortedDVV :=
  h.placed.sorted a

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
