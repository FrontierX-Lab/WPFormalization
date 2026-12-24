import Papers.WP.Proof.AlgebraicGeometry.ActualDelignePointSupport

/-! Actual coefficients of the dual section on the complement of its
unique possible pole. -/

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

variable [IsClosedImmersion p]

private theorem one_off (h : V ≤ O i) (hv : V ≤ actualSectionComplement p) :
    ∃ s : Γ(pointed F p (r + 1),V), read F p (inc F p (r + 1)) h s = 1 := by
  apply coeff_lift
  by_contra hh
  have hm := (point_open F p (1 : Γ(X,V))).mpr hh
  rw [Scheme.basicOpen_of_isUnit (X) isUnit_one] at hm
  exact hv hm (Set.mem_range_self _)

def off (h : V ≤ O i) (hv : V ≤ actualSectionComplement p) : Γ(X,V) :=
  read F p a h (one_off F p h hv).choose

theorem off_spec (h : V ≤ O i) (hv : V ≤ actualSectionComplement p)
    (s : Γ(pointed F p (r + 1),V)) :
    read F p a h s = read F p (inc F p (r + 1)) h s * off F p a h hv := by
  have he := cross F p a h s (one_off F p (r := r) h hv).choose
  rw [(one_off F p h hv).choose_spec,one_mul,mul_comm] at he
  exact he

theorem off_res (h : V ≤ O i) (hv : V ≤ actualSectionComplement p) (k : T ≤ V) :
    res k (off F p a h hv) = off F p a (k.trans h) (k.trans hv) := by
  let s := (one_off F p (r := r) h hv).choose
  change res k (read F p a h s) = _
  rw [← shrink F p a h,off_spec F p a _ (k.trans hv),shrink F p _ h]
  rw [show read F p (inc F p (r + 1)) h s = 1 from (one_off F p h hv).choose_spec,
    map_one,one_mul]

theorem off_change (h : V ≤ O i) (l : V ≤ O j) (hv : V ≤ actualSectionComplement p) :
    off F p a l hv = res (le_inf h l) (U i j) ^ r * off F p a h hv := by
  let s := (one_off F p (r := r) l hv).choose
  have hs : read F p (inc F p (r + 1)) l s = 1 := (one_off F p l hv).choose_spec
  have he := compatible F p a h l s
  rw [off_spec F p a h hv,compatible F p _ h l s,hs,mul_one,map_pow,
    pow_one,pow_succ] at he
  apply ((unit F i j).map (res (le_inf h l))).mul_left_cancel
  change res (le_inf h l) (U i j) * read F p a l s = _
  rw [← he]
  ac_rfl

theorem off_live (h : V ≤ O i) (hv : V ≤ actualSectionComplement p) :
    (X).basicOpen (off F p a h hv) ≤ live F p a := by
  intro x hx
  exact (mem_live F p a).mpr ⟨i,V,h,(one_off F p h hv).choose,hx⟩

theorem off_pole (h : V ≤ O i) (k : T ≤ V) (ht : T ≤ actualSectionComplement p)
    (s : Γ(pointed F p (r + 1),V)) :
    res k (read F p a h s) = res k (read F p (inc F p (r + 1)) h s) *
      off F p a (k.trans h) ht := by
  rw [← shrink F p a h,off_spec F p a _ ht,shrink F p _ h]

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split
