import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneGenerationAway

/-! A dual section cannot be nonzero on an open separated from the pole.
The descent argument uses only sections on the original reducible curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.GroundSections WP.AlgebraicGeometry.CurveGenus
open scoped DirectSum

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Split

local notation:max "pt " K:max => Spec (CommRingCat.of K)

open ArbitraryLogarithmic WP.Geometry.Prestable

variable {K : Type} [Field K] {g n k d e r : ℕ}
    (F : StableMarkedCurveFamily (pt K) g n)
local notation "A" => actualStableLogarithmicFiniteFrames_arbitraryBase F
local notation "q" => F.prestable.projection
local notation "X" => F.prestable.curve

local notation "nv" => actualZariskiLinePowerSections_nonvanishing (opens F) (units F)
local notation "O" => opens F
local notation "U" => units F
local notation "W₀" => W (opens F)
local notation "res" => openCoefficientRestriction

variable (p : pt K ⟶ F.prestable.curve) {m : ℕ} {V T : F.prestable.curve.Opens}
    {i j : Fin (actualStableLogarithmicFiniteFrames_arbitraryBase F).size}

variable (a : pointed F p (r + 1) ⟶ power F 1)

def live : (X).Opens :=
  ⨆ (i) (V : (X).Opens) (h : V ≤ O i) (s : Γ(pointed F p (r + 1),V)),
    (X).basicOpen (read F p a h s)

theorem mem_live {x : X} :
    x ∈ live F p a ↔ ∃ i, ∃ (V : (X).Opens) (h : V ≤ O i) (s : Γ(pointed F p (r + 1),V)),
      x ∈ (X).basicOpen (read F p a h s) := by
  simp only [live, Opens.mem_iSup]

theorem live_no_mark (b : pointed F p (r + 1) ⟶ canonical F) (l : Fin n) :
    F.prestable.marks l (IsLocalRing.closedPoint K) ∉ live F p (b ≫ includeCanonical F) := by
  intro hx
  obtain ⟨_,_,h,s,hs⟩ := (mem_live F p _).mp hx
  exact mark_excluded F p b h s l hs

theorem outside_descent (h : V ≤ O i) (s : Γ(pointed F p (r + 1),V))
    (hu : IsUnit (read F p a h s)) (hz : p (IsLocalRing.closedPoint K) ∈ V)
    {x : X} (hx : x ∈ live F p a) (l : ℕ) (b : Sections F (l * r)) (hb : x ∈ nv b)
    (he : res (le_inf le_top h) (b.val i) = 0) : False := by
  let _ := stable_noetherian F
  let _ := stable_reduced F
  obtain ⟨j,T,k,t,ht⟩ := (mem_live F p _).mp hx
  revert b
  induction l with
  | zero =>
    rw [Nat.zero_mul]
    intro b hb he
    have hp : Passes F p b := by
      apply (passes_iff F p b).mpr
      intro hmem
      have hm : p (IsLocalRing.closedPoint K) ∈
          (X).basicOpen (res (le_inf le_top h) (b.val i)) := by
        rw [res_basic,chart_eq O U b (unit F)]
        exact ⟨hz,hmem,h hz⟩
      rw [he,Scheme.basicOpen_zero] at hm
      exact hm
    rw [zero_constant F p b hp] at hb
    exact hb
  | succ l ih =>
    rw [Nat.succ_mul]
    intro b hb he
    have hp : Passes F p b := by
      apply (passes_iff F p b).mpr
      intro hmem
      have hm : p (IsLocalRing.closedPoint K) ∈
          (X).basicOpen (res (le_inf le_top h) (b.val i)) := by
        rw [res_basic,chart_eq O U b (unit F)]
        exact ⟨hz,hmem,h hz⟩
      rw [he,Scheme.basicOpen_zero] at hm
      exact hm
    obtain ⟨c,_,hc,hc'⟩ := lower_at F p a k t ht b hp hb
    apply ih c hc
    apply (point_cartier F p a h s hu).1.left
    have he' := hc' i V h s
    rw [he,mul_zero] at he'
    exact he'.trans (mul_zero _).symm

theorem live_subset [IsAlgClosed K] [CharZero K] (hr : 2 < 2 * g + n)
    (hr' : 0 < r) (h : V ≤ O i) (s : Γ(pointed F p (r + 1),V))
    (hu : IsUnit (read F p a h s)) (hz : p (IsLocalRing.closedPoint K) ∈ V)
    (C : Set X) (hc : IsClosed C) (hv : (V : Set X) ⊆ C) :
    (live F p a : Set X) ⊆ C := by
  let _ := stable_noetherian F
  let _ := stable_reduced F
  intro x hx
  by_contra he
  obtain ⟨l,b,hb,hl⟩ := basis F hr hr' (T := ⟨Cᶜ,hc.isOpen_compl⟩) (x := x) he
  apply outside_descent F p a h s hu hz hx l b hb
  apply isNilpotent_iff_eq_zero.mp
  apply ((X).isNilpotent_iff_basicOpen_eq_bot_of_isCompact (NoetherianSpace.isCompact _) _).mpr
  rw [res_basic,chart_eq O U b (unit F)]
  exact bot_unique (fun _ hy => (hl hy.2.1 (hv hy.1)).elim)

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split
