import Papers.WP.Proof.External.Classical.ActualGradedHyperplaneLifting

/-! If every coordinate eventually moves each vector into a fixed family
and this family is saturated by all coordinates together, it is the whole system. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations

open NativeCuts


namespace GradedSections

variable {K ι : Type} [Field K]

namespace System

variable {V U : System K ι}


def LocallyFull (V : System K ι) (D : V.Pieces) : Prop :=
  ∀ (i : ι) (n : ℕ) (v : V.obj n), ∃ k : ℕ, v ∈ (V.divide i)^[k] D n

def saturate (V : System K ι) (D : V.Pieces) : V.Pieces := ⨅ i, V.divide i D

variable {D : V.Pieces}

theorem saturate_mono (V : System K ι) : Monotone V.saturate :=
  fun _ _ h => iInf_mono fun i => V.divide_mono i h

theorem Invariant.le_saturate (h : V.Invariant D) : D ≤ V.saturate D :=
  le_iInf fun i => h.le_divide i

theorem Invariant.saturate (h : V.Invariant D) : V.Invariant (V.saturate D) := by
  intro n i x hx
  rw [System.saturate, iInf_apply, Submodule.mem_iInf] at hx ⊢
  exact fun j => (h.divide j) n i (hx j)

theorem LocallyFull.mono (h : V.LocallyFull D) {E : V.Pieces} (hde : D ≤ E) :
    V.LocallyFull E := by
  intro i n v
  obtain ⟨k, hk⟩ := h i n v
  exact ⟨k, (V.divide_mono i).iterate k hde n hk⟩

theorem LocallyFull.last_outside (h : V.LocallyFull D)
    (hd : V.Invariant D) (hne : D ≠ ⊤) (S : Finset ι) :
    ∃ (n : ℕ) (v : V.obj n), v ∉ D n ∧ ∀ i ∈ S, V.step n i v ∈ D (n + 1) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    by_contra! home
    exact hne (top_unique fun n v _ => by
      by_contra hn
      obtain ⟨i, hi, _⟩ := home n v hn
      exact Finset.notMem_empty _ hi)
  | @insert i S hi ih =>
    obtain ⟨n, v, hv, hu⟩ := ih
    obtain ⟨k, hk⟩ := h i n v
    induction k generalizing n with
    | zero => exact (hv hk).elim
    | succ k ih =>
      rw [Function.iterate_succ_apply'] at hk
      by_cases hstep : V.step n i v ∈ D (n + 1)
      · refine ⟨n, v, hv, fun j hj => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hstep
        · exact hu _ hj
      · apply ih (n + 1) (V.step n i v) hstep _ hk
        intro j hj
        rw [V.comm]
        exact hd _ _ (hu j hj)

theorem LocallyFull.top_of_fixed [Finite ι] (h : V.LocallyFull D) (hd : V.Invariant D)
    (he : V.saturate D = D) : D = ⊤ := by
  classical
  let _ := Fintype.ofFinite ι
  by_contra hn
  obtain ⟨n, v, hv, hu⟩ := h.last_outside hd hn Finset.univ
  apply hv
  rw [← he, saturate, iInf_apply, Submodule.mem_iInf]
  exact fun i => hu i (Finset.mem_univ _)

end System
end GradedSections
end WP.NefFoundations
