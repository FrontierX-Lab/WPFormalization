import Papers.WP.Proof.AlgebraicGeometry.ActualDelignePointFrameCoordinates

/-! Multiplication by a dual section of the point ideal lowers powers on
sections vanishing at the point. The multiplication identity is valid on
arbitrary subopens, without cancelling a generator of the ideal. -/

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

def Passes (b : Sections F d) : Prop := ∀ i, p.app (W₀ i) (b.val i) = 0

def Preserves (a : pointed F p e ⟶ power F m) : Prop :=
  ∀ i (T : (X).Opens) (h : T ≤ O i) (t : Γ(pointed F p e,T)), p.app T (read F p a h t) = 0

theorem cross (a : pointed F p e ⟶ power F m) (h : T ≤ O i) (s t : Γ(pointed F p e,T)) :
    read F p (inc F p e) h t * read F p a h s =
      read F p a h t * read F p (inc F p e) h s := by
  let r := read F p (inc F p e) h
  have he : r t • s = r s • t := by
    apply read_inj F p h
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    exact mul_comm _ _
  have hh := congrArg (read F p a h) he
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm _ (read F p a h t)] at hh
  exact hh

variable {r : ℕ} (a : pointed F p (r + 1) ⟶ power F 1)
    (b : Sections F (m + r))
    (s : ∀ j, Γ(pointed F p (r + 1), W (opens F) j))

private theorem descend (hs : ∀ j, read F p (inc F p (r + 1)) (i := j)
    (V := W₀ j) inf_le_right (s j) = b.val j) :
    ∃ c : Sections F m, ∀ j, c.val j = read F p a (i := j) (V := W₀ j) inf_le_right (s j) := by
  refine ⟨⟨fun i => read F p a (i := i) (V := W₀ i) inf_le_right (s i), ?_⟩, fun _ => rfl⟩
  intro i j
  let D := ⊤ ⊓ (O i ⊓ O j)
  let l : D ≤ W₀ i := le_inf le_top (inf_le_right.trans inf_le_left)
  let k : D ≤ W₀ j := le_inf le_top (inf_le_right.trans inf_le_right)
  let u : D ≤ O i := l.trans inf_le_right
  let v : D ≤ O j := k.trans inf_le_right
  let w := res (le_inf u v) (U i j)
  let x := openModuleRestriction _ l (s i)
  let y := openModuleRestriction _ k (s j)
  let f := inc F p (r + 1)
  have ex : read F p f u x = w^(m + r) * read F p f v y := by
    dsimp only [x, y, u, v, f]
    rw [shrink, shrink, hs, hs]
    all_goals try exact inf_le_right
    have hb := b.property i j
    change res l (b.val i) = res (le_inf u v) (U i j ^ (m + r)) * res k (b.val j) at hb
    rw [map_pow] at hb
    exact hb
  have ey := compatible F p f u v y
  rw [map_pow] at ey
  have he : w • x = w^m • y := by
    apply read_inj F p u
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, ex, ey, pow_add, pow_succ]
    dsimp only [w]
    ac_rfl
  have hz := congrArg (read F p a u) he
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, compatible F p a u v y, pow_one] at hz
  change res l (read F p a _ (s i)) =
    res (le_inf u v) (U i j ^ m) * res k (read F p a _ (s j))
  rw [map_pow, ← shrink, ← shrink]
  apply ((unit F i j).map (res (le_inf u v))).mul_left_cancel
  change w * read F p a u x = w * (w^m * read F p a v y)
  rw [hz]
  dsimp only [w]
  ac_rfl

theorem lower (hb : Passes F p b) :
    ∃ c : Sections F m, (Preserves F p a → Passes F p c) ∧
    ∀ i (T : (X).Opens) (h : T ≤ O i) (t : Γ(pointed F p (r + 1),T)),
      read F p (inc F p (r + 1)) h t * res (le_inf le_top h) (c.val i) =
        read F p a h t * res (le_inf le_top h) (b.val i) := by
  choose s hs using fun j => coeff_lift F p (e := r + 1) (i := j) inf_le_right (b.val j) (hb j)
  obtain ⟨c,hc⟩ := descend F p a b s hs
  refine ⟨c, ?_, ?_⟩
  · intro ha j
    rw [hc]
    exact ha _ _ _ _
  · intro j T h t
    let l : T ≤ W₀ j := le_inf le_top h
    have hh := cross F p a (l.trans inf_le_right) (openModuleRestriction _ l (s j)) t
    rw [shrink, shrink, hs, ← hc] at hh
    · exact hh
    all_goals exact inf_le_right

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split
