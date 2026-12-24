import Papers.WP.Proof.AlgebraicGeometry.ActualDelignePointCoefficient

/-! Sections of the actual logarithmic power on an arbitrary scheme
mapping to the original stable curve. -/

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

variable {Y : Scheme.{0}} (f : Y ⟶ F.prestable.curve)
abbrev charts (i : Fin (A).size) := f ⁻¹ᵁ O i

local notation "R" => charts F f
local notation "B" => actualZariskiGluedLine_restrictTransition (opens F) (units F) f
local notation "away" => actualZariskiLinePowerSections_nonvanishing (R) (B)

abbrev Along (d : ℕ) := actualZariskiLinePowerSections (R) (B) d

variable {D E : Y.Opens} (z : Along F f d)

def value (h : D ≤ f ⁻¹ᵁ O i) : Γ(Y,D) :=
  res (le_inf le_top h) (z.val i)

theorem value_res (h : D ≤ f ⁻¹ᵁ O i) (l : E ≤ D) :
    res l (value F f z h) = value F f z (l.trans h) := by
  unfold value
  rw [← RingHom.comp_apply, ← openCoefficientRestriction_trans]

theorem value_change (h : D ≤ f ⁻¹ᵁ O i) (k : D ≤ f ⁻¹ᵁ O j) :
    value F f z h = res (show D ≤ f ⁻¹ᵁ (O i ⊓ O j) from le_inf h k)
      (f.app (O i ⊓ O j) (U i j)) ^ d * value F f z k := by
  let Z := ⊤ ⊓ (f ⁻¹ᵁ O i ⊓ f ⁻¹ᵁ O j)
  let l : Z ≤ W (R) i := le_inf le_top (inf_le_right.trans inf_le_left)
  let m : Z ≤ W (R) j := le_inf le_top (inf_le_right.trans inf_le_right)
  let n : Z ≤ f ⁻¹ᵁ (O i ⊓ O j) := inf_le_right
  let e : D ≤ Z := le_inf le_top (le_inf h k)
  have hz := z.property i j
  change res l (z.val i) = res n (f.app (O i ⊓ O j) (U i j) ^ d) * res m (z.val j) at hz
  have hs := congrArg (res e) hz
  simp only [map_mul, ← RingHom.comp_apply, ← openCoefficientRestriction_trans] at hs
  rw [map_pow] at hs
  exact hs

theorem along_unit (i j : Fin (A).size) : IsUnit (B i j) :=
  (unit F i j).map (f.app (O i ⊓ O j)).hom

theorem value_open (h : D ≤ f ⁻¹ᵁ O i) :
    Y.basicOpen (value F f z h) = D ⊓ away z := by
  change Y.basicOpen (Y.presheaf.map (homOfLE (show D ≤ W (R) i from le_inf le_top h)).op
    (z.val i)) = _
  rw [Scheme.basicOpen_res, chart_eq (R) (B) z (along_unit F f)]
  exact le_antisymm (inf_le_inf_left _ inf_le_left)
    (le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans h)))

theorem along_power (hr : 0 < r) (s : Along F f 1) :
    ∃ t : Along F f r, away t = away s := by
  have hn : ∃ t : Along F f r, ∀ i, t.val i = s.val i ^ r := by
    refine ⟨⟨fun i => s.val i ^ r, ?_⟩, fun _ => rfl⟩
    intro i j
    simpa only [map_pow,pow_one,mul_pow] using congrArg (· ^ r) (s.property i j)
  obtain ⟨t,ht⟩ := hn
  refine ⟨t,iSup_congr fun i => ?_⟩
  change Y.basicOpen (t.val i) = Y.basicOpen (s.val i)
  rw [ht,Scheme.basicOpen_pow Y _ hr]

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split
