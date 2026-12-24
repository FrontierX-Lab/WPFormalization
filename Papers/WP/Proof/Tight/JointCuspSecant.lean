import Papers.WP.Proof.Tight.JointCuspPair
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualAxisCornerPaths

/-! Consecutive hits give simple arcs in the marked metric, even when
other components of the surface have positive boundary lengths. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.CuspSecant
open Set Function MeasureTheory External
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.CutTree WP.V5.Local.CuspLabels
open WP.V5.Local.MarkedReference WP.V5.Stage1.DisjointCarriers
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
open TightMoments WP.V5.Stage1.CoherentLift
open Protected CuspDefect CuspShore

open PrunedWeights WP.V5.Local.BorderedWP CuspAxisTest
open CuspChallenge WP.V5.Local.BasedCarrier
open scoped unitInterval
open WP.V5.Local.ConformalWitness.RootedGeodesics CuspPair

section Universal
variable {Γ : SurfaceGroup} (a b : ActualSimpleOriginalCurve Γ)
local notation "π" => projection Γ
local notation "A" => a.val.axis
local notation "τ" => a.val.period

def Clear (s t : ℝ) : Prop :=
  s < t ∧ t < s + (τ) ∧ ∀ r ∈ Ioo s t, (π) ((A) r) ∉ pslAxisTrace Γ b.val

lemma periodic : Periodic ((π) ∘ (A)) (τ) := by
  intro s
  change (π) ((A) (s + (τ))) = (π) ((A) s)
  rw [← a.val.translates]
  exact projection_smul Γ a.val.deck _

lemma injective (s : ℝ) : InjOn ((π) ∘ (A)) (Ico s (s + (τ))) := by
  intro x hx y hy h
  have h₁ : x - s ∈ Icc 0 (τ) := ⟨sub_nonneg.mpr hx.1, by linarith [hx.2]⟩
  have h₂ : y - s ∈ Icc 0 (τ) := ⟨sub_nonneg.mpr hy.1, by linarith [hy.2]⟩
  have he : ((π) ∘ (A)) (s + (x - s)) = ((π) ∘ (A)) (s + (y - s)) := by simpa using h
  rcases periodic_shift_closed_fibers a.val.period_pos (periodic a) a.property s _ _ h₁ h₂ he
    with h' | h' | h'
  · linarith
  · linarith [h'.2, hy.2]
  · linarith [h'.1, hx.2]

theorem segment (s t : ℝ) (h : s < t) (ht : t < s + (τ)) :
    ∃ U : Path ((A) s) ((A) t), Injective ((π) ∘ U) ∧ range U ⊆ (A) '' Icc s t := by
  let U := actualOriginalAffinePath (A) a.val.isometry.continuous s t
  let f (u : I) := s + u.val * (t - s)
  have hf (u : I) : f u ∈ Icc s t := by
    dsimp only [f]
    exact ⟨le_add_of_nonneg_right (mul_nonneg u.property.1 (sub_nonneg.mpr h.le)),
      by nlinarith [mul_nonneg (sub_nonneg.mpr u.property.2) (sub_nonneg.mpr h.le)]⟩
  refine ⟨U, ?_, ?_⟩
  · intro x y he
    have h' (u : I) : f u ∈ Ico s (s + (τ)) := ⟨(hf u).1, (hf u).2.trans_lt ht⟩
    have he' : f x = f y := injective a s (h' x) (h' y) he
    exact Subtype.ext (mul_right_cancel₀ (sub_ne_zero.mpr h.ne') (add_left_cancel he'))
  rintro _ ⟨u, rfl⟩
  exact ⟨_, hf u, rfl⟩

theorem complement (s t : ℝ) (h : s < t) (ht : t < s + (τ)) :
    dist ((A) t) ((A) s) + dist ((A) t) ((a.val.deck : PSL2) • (A) s) = (τ) := by
  rw [a.val.translates, a.val.isometry.dist_eq, a.val.isometry.dist_eq,
    Real.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr h), abs_of_neg (sub_neg.mpr ht)]
  ring

end Universal

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}
  {L : Fin n → ℝ} (ρ : MarkedRepresentation P L)

local notation "G" => markedImage ρ
local notation "π" => projection (G)

theorem join (a b : ActualSimpleOriginalCurve (G)) (s t u v : ℝ)
    (ha : Clear a b s t) (hb : Clear b a u v) (he : a.val.axis t = b.val.axis v) :
    Join ρ (a.val.axis s) (a.val.axis t) ((b.val.deck : PSL2) • b.val.axis u) := by
  obtain ⟨U, hU, hU'⟩ := segment a s t ha.1 ha.2.1
  obtain ⟨V, hV, hV'⟩ := segment b v (u + b.val.period) hb.2.1
    (add_lt_add_left hb.1 _)
  rw [b.val.translates]
  have h : ∃ W : Path (a.val.axis t) (b.val.axis (u + b.val.period)),
      Injective ((π) ∘ W) ∧ range W ⊆ range b.val.axis := by
    rw [he]
    exact ⟨V, hV, hV'.trans (image_subset_range _ _)⟩
  obtain ⟨W, hW, hW'⟩ := h
  refine ⟨U, W, hU, hW, ?_⟩
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  obtain ⟨r, hr, hr'⟩ := hU' (mem_range_self x)
  change (π) (W y) = (π) (U x) at hy
  change (π) (U x) = _ ∨ (π) (U x) = _
  rw [← hr'] at hy ⊢
  rcases hr.1.eq_or_lt with h | h
  · exact Or.inl (congrArg ((π) ∘ a.val.axis) h.symm)
  rcases hr.2.eq_or_lt with h' | h'
  · exact Or.inr (congrArg ((π) ∘ a.val.axis) h')
  exact (ha.2.2 r ⟨h, h'⟩ ⟨_, hW' (mem_range_self y), hy⟩).elim

end WP.V5.GenuineChildCut.CuspSecant
end
