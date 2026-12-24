import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneCanonicalInjection

/-! For every power of degree at least two, no node or marking can be
a base point. Only unmarked smooth points remain in the generation test. -/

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

variable {K : Type} [Field K] {g n k d e : ℕ}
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

theorem mark_excluded (b : pointed F p e ⟶ canonical F)
    (h : V ≤ O i) (s : Γ(pointed F p e,V)) (l : Fin n) :
    F.prestable.marks l (IsLocalRing.closedPoint K) ∉
      (X).basicOpen (read F p (b ≫ includeCanonical F) h s) := by
  intro hz
  obtain ⟨D,hD,k,_,he⟩ := canonical_chart F h ((X).basicOpen_le _ hz)
  have hm := he l (b.app D (openModuleRestriction _ k s))
  change (F.prestable.marks l).app D
    (read F p (b ≫ includeCanonical F) (k.trans h) (openModuleRestriction _ k s)) = 0 at hm
  rw [shrink F p _ h] at hm
  have hy : F.prestable.marks l (IsLocalRing.closedPoint K) ∈
      (X).basicOpen (res k (read F p (b ≫ includeCanonical F) h s)) := by
    rw [res_basic]
    exact ⟨hD,hz⟩
  exact (point_open F (F.prestable.marks l) _).mp hy hm

variable [IsAlgClosed K] [CharZero K] {r : ℕ}
    (hr : 2 < 2 * g + n) (hr' : 0 < r)
include hr hr'

theorem obstruction_location (hp : p ≫ q = 𝟙 _) (b : pointed F p (r + 1) ⟶ canonical F)
    (hb : b ≠ 0) :
    SmoothAt q (p (IsLocalRing.closedPoint K)) ∧
    ∀ l, p (IsLocalRing.closedPoint K) ≠ F.prestable.marks l (IsLocalRing.closedPoint K) := by
  have ha := include_ne_zero F p b hb
  refine ⟨smooth_exception F p hp _ hr hr' ha,?_⟩
  obtain ⟨i,V,_,hz,h,s,hu⟩ := exceptional F p _ hr hr' ha
  intro l hl
  apply mark_excluded F p b h s l
  rw [Scheme.basicOpen_of_isUnit (X) hu, ← hl]
  exact hz

theorem node_or_mark (hp : p ≫ q = 𝟙 _)
    (h : ¬ SmoothAt q (p (IsLocalRing.closedPoint K)) ∨
      ∃ l, p (IsLocalRing.closedPoint K) = F.prestable.marks l (IsLocalRing.closedPoint K)) :
    Function.Surjective (actualFramedLinePower_pullbackOpen O U p (r + 1) ⊤) := by
  apply eval_surj F p hp
  have hz (b : pointed F p (r + 1) ⟶ canonical F) : b = 0 := by
    by_contra hb
    obtain ⟨hs,hm⟩ := obstruction_location F p hr hr' hp b hb
    rcases h with hn | ⟨l,hl⟩
    · exact hn hs
    · exact hm l hl
  exact ⟨fun a b => (hz a).trans (hz b).symm⟩

theorem generated_of_smooth (hs : ∀ t : pt K ⟶ X, t ≫ q = 𝟙 _ →
    SmoothAt q (t (IsLocalRing.closedPoint K)) →
    (∀ l, t (IsLocalRing.closedPoint K) ≠ F.prestable.marks l (IsLocalRing.closedPoint K)) →
    Subsingleton (pointed F t (r + 1) ⟶ canonical F)) : Generated F (r + 1) := by
  apply generated F
  intro t ht
  have hz (b : pointed F t (r + 1) ⟶ canonical F) : b = 0 := by
    by_contra hb
    obtain ⟨hsm,hm⟩ := obstruction_location F t hr hr' ht b hb
    exact hb ((hs t ht hsm hm).elim _ _)
  exact ⟨fun a b => (hz a).trans (hz b).symm⟩

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split
