import Papers.WP.Proof.AlgebraicGeometry.ActualDelignePointLower

/-! Control of the nonvanishing loci under descent. -/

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

theorem res_basic (h : T ≤ V) (s : Γ(X, V)) :
    (X).basicOpen (res h s) = T ⊓ (X).basicOpen s :=
  (X).basicOpen_res s (homOfLE h).op

theorem passes_iff (s : Sections F d) : Passes F p s ↔
    p (IsLocalRing.closedPoint K) ∉ nv s := by
  constructor
  · intro h hx
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hx
    have hmem : IsLocalRing.closedPoint K ∈ (pt K).basicOpen (p.app (W₀ i) (s.val i)) := by
      rw [← Scheme.preimage_basicOpen]
      exact hi
    rw [h, Scheme.basicOpen_zero] at hmem
    exact hmem
  · intro h i
    apply isNilpotent_iff_eq_zero.mp
    apply ((pt K).isNilpotent_iff_basicOpen_eq_bot_of_isCompact (Set.toFinite _).isCompact _).mpr
    rw [← Scheme.preimage_basicOpen]
    apply bot_unique
    intro t ht
    have he : t = IsLocalRing.closedPoint K := Subsingleton.elim _ _
    subst t
    exact (h (le_iSup (actualZariskiLinePowerSections_chartOpen O U s) i ht)).elim

theorem zero_constant (s : Sections F 0) (hs : Passes F p s) : nv s = ⊥ := by
  obtain ⟨w,rfl⟩ := (actualZariskiLineSectionRing_degreeZeroIso O U (A).covers).surjective s
  obtain ⟨b,rfl⟩ := (stable_fibre F).constants.surjective w
  by_cases hb : b = 0
  · subst b
    apply bot_unique
    intro x hx
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hx
    change x ∈ (X).basicOpen (res (show W₀ i ≤ ⊤ from le_top) (constants q 0)) at hi
    rw [map_zero, map_zero, Scheme.basicOpen_zero] at hi
    exact hi
  · exfalso
    apply (passes_iff F p _).mp hs
    let z := p (IsLocalRing.closedPoint K)
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp ((A).covers.symm ▸ Opens.mem_top z)
    refine Opens.mem_iSup.mpr ⟨i,?_⟩
    let h : W₀ i ≤ ⊤ := le_top
    change z ∈ (X).basicOpen (res h (constants q b))
    have hu := ((isUnit_iff_ne_zero.mpr hb).map (constants q).hom).map (res h)
    rw [Scheme.basicOpen_of_isUnit (X) (f := res h (constants q b)) hu]
    exact ⟨trivial,hi⟩

theorem multiple (s : Sections F d) (hr : 0 < e) :
    ∃ t : Sections F (d * e), nv t = nv s := by
  have h : ∃ t : Sections F (d * e), ∀ i, t.val i = s.val i ^ e := by
    refine ⟨⟨fun i => s.val i ^ e, ?_⟩, fun _ => rfl⟩
    intro i j
    let D := ⊤ ⊓ (O i ⊓ O j)
    let l : D ≤ W₀ i := le_inf le_top (inf_le_right.trans inf_le_left)
    let k : D ≤ W₀ j := le_inf le_top (inf_le_right.trans inf_le_right)
    let a : D ≤ O i ⊓ O j := inf_le_right
    have hs := s.property i j
    change res l (s.val i) = res a (U i j ^ d) * res k (s.val j) at hs
    change res l (s.val i ^ e) = res a (U i j ^ (d * e)) * res k (s.val j ^ e)
    rw [pow_mul, map_pow, hs, mul_pow]
    simp only [map_pow]
  obtain ⟨t,ht⟩ := h
  refine ⟨t, iSup_congr fun i => ?_⟩
  change (X).basicOpen (t.val i) = (X).basicOpen (s.val i)
  rw [ht, Scheme.basicOpen_pow _ _ hr]

variable {r : ℕ} (a : pointed F p (r + 1) ⟶ power F 1)

theorem lower_at (h : T ≤ O i) (t : Γ(pointed F p (r + 1),T))
    {x : X} (hx : x ∈ (X).basicOpen (read F p a h t)) (b : Sections F (m + r))
    (hb : Passes F p b) (hy : x ∈ nv b) :
    ∃ c : Sections F m, (Preserves F p a → Passes F p c) ∧ x ∈ nv c ∧
    ∀ j (V : (X).Opens) (k : V ≤ O j) (s : Γ(pointed F p (r + 1),V)),
      read F p (inc F p (r + 1)) k s * res (le_inf le_top k) (c.val j) =
        read F p a k s * res (le_inf le_top k) (b.val j) := by
  obtain ⟨c,hc,he⟩ := lower F p a b hb
  refine ⟨c,hc,?_,he⟩
  have ht : x ∈ T := (X).basicOpen_le _ hx
  have hn : x ∈ (X).basicOpen (read F p a h t * res (le_inf le_top h) (b.val i)) := by
    rw [Scheme.basicOpen_mul, res_basic, chart_eq O U b (unit F)]
    exact ⟨hx,ht,hy,h ht⟩
  rw [← he i T h t, Scheme.basicOpen_mul, res_basic, chart_eq O U c (unit F)] at hn
  exact hn.2.2.1

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split
