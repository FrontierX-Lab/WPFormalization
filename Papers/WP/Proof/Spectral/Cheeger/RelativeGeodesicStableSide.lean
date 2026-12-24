import Mathlib.Topology.Neighborhoods
import Mathlib.Order.Filter.AtTopBot.Basic

/-! Recover a regular open limit side from local stabilization of side labels. -/

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace WP.Spectral.RelativeGeodesic

/-- Points eventually on the chosen side. -/
def eventualSide {X : Type*} (side : ℕ → Set X) : Set X :=
  {x | ∀ᶠ n in atTop, x ∈ side n}

/-- Regularize the limiting color after ignoring the original boundary
and the points to which contractible families contract. -/
def regularLimitSide {X : Type*} [TopologicalSpace X] (side : ℕ → Set X)
    (ignored : Set X) : Set X :=
  interior (closure (interior (eventualSide side \ ignored)))

theorem isOpen_regularLimitSide {X : Type*} [TopologicalSpace X] (side : ℕ → Set X)
    (ignored : Set X) : IsOpen (regularLimitSide side ignored) := isOpen_interior

theorem regularOpen_regularLimitSide {X : Type*} [TopologicalSpace X] (side : ℕ → Set X)
    (ignored : Set X) :
    interior (closure (regularLimitSide side ignored)) = regularLimitSide side ignored := interior_closure_idem

/-- The eventual color can be extended across the remnants of collapsing
contractible families and original boundary collars. Off the geodesic
walls, this color is required to be locally constant after disregarding
those remnants. -/
def LocallyStableColors {X : Type*} [TopologicalSpace X]
    (side : ℕ → Set X) (ignored walls : Set X) : Prop :=
  ∀ x ∉ walls, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
    (V \ ignored ⊆ eventualSide side ∨ Disjoint (V \ ignored) (eventualSide side))

/-- The regularized side has its frontier on the limiting geodesic walls.
On the complement of the walls and the negligible remnants it keeps
the original limiting color. -/
theorem regularLimitSide_off_wall {X : Type*} [TopologicalSpace X]
    {side : ℕ → Set X} {walls ignored : Set X}
    (hClosed : IsClosed ignored) (hDense : Dense ignoredᶜ)
    (hLocal : LocallyStableColors side ignored walls) :
    frontier (regularLimitSide side ignored) ⊆ walls ∧
      ∀ x ∉ walls, x ∉ ignored → (x ∈ regularLimitSide side ignored ↔ x ∈ eventualSide side) := by
  have hPoint (x : X) (hx : x ∉ walls) :
      x ∉ frontier (regularLimitSide side ignored) ∧
        (x ∉ ignored → (x ∈ regularLimitSide side ignored ↔ x ∈ eventualSide side)) := by
    obtain ⟨V, hOpen, hxV, hFull | hEmpty⟩ := hLocal x hx
    · have hSub : V \ ignored ⊆ interior (eventualSide side \ ignored) :=
        interior_maximal (fun y hy => ⟨hFull hy, hy.2⟩)
          (hOpen.inter hClosed.isOpen_compl)
      have hVClosure : V ⊆ closure (V \ ignored) :=
        hDense.open_subset_closure_inter hOpen
      have hIn : x ∈ regularLimitSide side ignored :=
        interior_maximal (hVClosure.trans (closure_mono hSub)) hOpen hxV
      exact ⟨fun hfront => hfront.2 (by
        rwa [(isOpen_regularLimitSide side ignored).interior_eq]),
        fun hn => iff_of_true hIn (hFull ⟨hxV, hn⟩)⟩
    · have hV : eventualSide side \ ignored ⊆ Vᶜ :=
        fun _ hy hV => disjoint_left.mp hEmpty ⟨hV, hy.2⟩ hy.1
      have hClosure : closure (regularLimitSide side ignored) ⊆ Vᶜ := by
        apply closure_minimal _ hOpen.isClosed_compl
        exact interior_subset.trans
          (closure_minimal (interior_subset.trans hV) hOpen.isClosed_compl)
      have hOut : x ∉ closure (regularLimitSide side ignored) := fun h => hClosure h hxV
      exact ⟨fun hf => hOut hf.1, fun hn =>
        iff_of_false (fun hs => hOut (subset_closure hs))
          (disjoint_left.mp hEmpty ⟨hxV, hn⟩)⟩
  exact ⟨fun x hx => Classical.byContradiction fun hn => (hPoint x hn).1 hx,
    fun x hx => (hPoint x hx).2⟩

theorem regularLimitSide_agrees_off_neighborhood {X : Type*} [TopologicalSpace X]
    {side U : ℕ → Set X} {walls ignored : Set X}
    (hClosed : IsClosed ignored) (hDense : Dense ignoredᶜ)
    (hLocal : LocallyStableColors side ignored walls)
    (hWalls : ∀ n, walls ⊆ U n) (hIgnored : ∀ n, ignored ⊆ U n)
    (hStable : ∀ n k, n ≤ k → ∀ x ∉ U n, x ∈ side k ↔ x ∈ side n) :
    ∀ n x, x ∉ U n → (x ∈ side n ↔ x ∈ regularLimitSide side ignored) := by
  intro n x hx
  rw [(regularLimitSide_off_wall hClosed hDense hLocal).2 x
    (fun h => hx (hWalls n h)) (fun h => hx (hIgnored n h))]
  constructor
  · intro hs
    exact (eventually_ge_atTop n).mono fun k hk => (hStable n k hk x hx).2 hs
  · intro hEv
    have hConst : ∀ᶠ _k : ℕ in atTop, x ∈ side n :=
      (eventually_ge_atTop n).mp (hEv.mono fun k hk hk' => (hStable n k hk' x hx).1 hk)
    exact hConst.exists.choose_spec

end WP.Spectral.RelativeGeodesic
