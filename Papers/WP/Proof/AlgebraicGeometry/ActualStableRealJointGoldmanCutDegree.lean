import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanReferencePair

/-! A forward oriented cut forces all signed peripheral periods to agree. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource

namespace Physical.Holonomy.Goldman.Periods

open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise

variable {g n : ℕ} {hr : 2 < 2 * g + n}
  {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : ClassicalFNCoordinates D L)
  {M : WPSource.GeometricMarkingGroup P}
  (C : BorderedWP.InversePrecompositionAction P L M)

local notation "d₀" => WP.dimension g n
local notation "V" => RealModel (WP.dimension g n)
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "Word" => Deck G.val
local notation "Raw" => BorderedWP.MarkedRepresentation P L
local notation "Idx" => Index (families hr)

variable {u : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P L}
  {x : RealModel (WP.dimension g n)} {j : Fin (WP.dimension g n)}
  {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P L}

local notation "Z₀" => BorderedWP.toMarkedClass ∘ u

theorem cut_based_character (R : Cut D j) (hp : ∀ a ∈ ends R, ForwardEnd P a)
    {a : Word} {l : List Word} (he : ends R = a :: l)
    {t : Fin n} (ht : IsConj (P.generator t) a) (i : Fin n) :
    ∃ χ : Word → ℝ, (∀ a b, χ (a * b) = χ a + χ b) ∧
      ∀ k, χ (P.generator k) = (if t = k then 1 else 0) - (if i = k then 1 else 0) := by
  by_cases hti : t = i
  · subst i
    exact ⟨fun _ => 0, fun _ _ => (zero_add _).symm, fun _ => (sub_self _).symm⟩
  obtain ⟨χ,ha,h₁,hi,h₀⟩ := reference_pair_at (G := G) P t i hti
  have hc {u v : Word} (h : IsConj u v) : χ v = χ u := by
    obtain ⟨d,rfl⟩ := isConj_iff.mp h
    have h₂ := ha d d⁻¹
    rw [mul_inv_cancel] at h₂
    have h₃ := ha 1 1
    rw [one_mul] at h₃
    rw [ha,ha]
    linarith
  have h₂ : χ (P.generator i) = -1 := by
    refine hi.resolve_left fun hi' => ?_
    have h₃ : 0 ≤ (l.map χ).sum := by
      apply List.sum_nonneg
      intro v hv
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hv
      obtain ⟨k,hk⟩ := hp b (by rw [he]; exact List.mem_cons_of_mem _ hb)
      rw [hc hk]
      by_cases ht' : t = k
      · subst k
        exact h₁.symm ▸ zero_le_one
      by_cases hi'' : i = k
      · subst k
        exact hi'.symm ▸ zero_le_one
      exact (h₀ k ht' hi'').ge
    have hz := cut_character_zero R χ ha
    rw [he,List.map_cons,List.sum_cons,hc ht,h₁] at hz
    linarith
  refine ⟨χ,ha,fun k => ?_⟩
  by_cases ht' : t = k
  · subst k
    simp [h₁,Ne.symm hti]
  by_cases hi' : i = k
  · subst k
    simp [h₂,hti]
  simp [h₀ k ht' hi',ht',hi']

theorem cut_reference_character (R : Cut D j) (hp : ∀ a ∈ ends R, ForwardEnd P a)
    (he : (ends R).length = n) (t i : Fin n) :
    ∃ χ : Word → ℝ, (∀ a b, χ (a * b) = χ a + χ b) ∧
      ∀ k, χ (P.generator k) = (if t = k then 1 else 0) - (if i = k then 1 else 0) := by
  cases hl : ends R with
  | nil =>
    rw [hl,List.length_nil] at he
    exact (Nat.not_lt_zero _ (t.isLt.trans_eq he.symm)).elim
  | cons a l =>
    obtain ⟨k,hk⟩ := hp a (by simp [hl])
    obtain ⟨f,hf,h₁⟩ := cut_based_character R hp hl hk t
    obtain ⟨g',hg,h₂⟩ := cut_based_character R hp hl hk i
    refine ⟨fun b => g' b - f b, fun a b => ?_, fun j => ?_⟩
    · dsimp only
      rw [hg,hf]
      ring
    dsimp only
    rw [h₂,h₁]
    ring

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
