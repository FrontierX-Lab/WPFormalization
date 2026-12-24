import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneComponentCoefficients

/-! Pair a section on a component directly with the dual section
of the point ideal, off the original point. -/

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
local notation "R" => charts F f
local notation "B" => actualZariskiGluedLine_restrictTransition (opens F) (units F) f
local notation "away" => actualZariskiLinePowerSections_nonvanishing (R) (B)

variable [IsClosedImmersion p] (z : Along F f r)
local notation "C" => actualSectionComplement p

def portion (h : V ≤ O i) (hv : V ≤ C) : Γ(Y, f ⁻¹ᵁ V) :=
  f.app V (off F p a h hv) * value F f z (f.preimage_mono h)

theorem along_res (k : T ≤ V) (s : Γ(X,V)) :
    f.app T (res k s) = res (f.preimage_mono k) (f.app V s) :=
  ConcreteCategory.congr_hom (f.naturality (homOfLE k).op) s

theorem portion_res (h : V ≤ O i) (hv : V ≤ C) (k : T ≤ V) :
    res (f.preimage_mono k) (portion F p a f z h hv) =
      portion F p a f z (k.trans h) (k.trans hv) := by
  unfold portion
  rw [map_mul, ← along_res F f k, off_res, value_res]

theorem portion_change (h : V ≤ O i) (l : V ≤ O j) (hv : V ≤ C) :
    portion F p a f z h hv = portion F p a f z l hv := by
  unfold portion
  rw [value_change F f z (f.preimage_mono h) (f.preimage_mono l), off_change F p a h l,
    map_mul, map_pow, along_res F f]
  rw [← mul_assoc, mul_comm (f.app V (off F p a h hv))]

def ProductOff (g : Γ(Y, f ⁻¹ᵁ C)) : Prop :=
  ∀ (i) (D : (X).Opens) (h : D ≤ O i) (hv : D ≤ C),
    res (f.preimage_mono hv) g = portion F p a f z h hv

theorem pair_off : ∃ w : Γ(Y, f ⁻¹ᵁ C), ProductOff F p a f z w := by
  let D (i) := C ⊓ O i
  let E (i) := f ⁻¹ᵁ D i
  let l (i) : D i ≤ O i := inf_le_right
  let k (i) : D i ≤ C := inf_le_left
  let s (i) := portion F p a f z (l i) (k i)
  have hc : f ⁻¹ᵁ C ≤ iSup E := by
    intro x hx
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp ((A).covers.symm ▸ Opens.mem_top (f x))
    exact Opens.mem_iSup.mpr ⟨i,hx,hi⟩
  have hm : TopCat.Presheaf.IsCompatible Y.presheaf E s := by
    intro i j
    let u : D i ⊓ D j ≤ D i := inf_le_left
    let v : D i ⊓ D j ≤ D j := inf_le_right
    change res (f.preimage_mono u) (portion F p a f z (l i) (k i)) =
      res (f.preimage_mono v) (portion F p a f z (l j) (k j))
    rw [portion_res F p a f z (l i) (k i) u,portion_res F p a f z (l j) (k j) v,
      portion_change F p a f z (u.trans (l i)) (v.trans (l j))]
  obtain ⟨w,hw,_⟩ := Y.sheaf.existsUnique_gluing' E _ (fun i => homOfLE (f.preimage_mono (k i)))
    hc s hm
  refine ⟨w,?_⟩
  intro i T h ht
  let u : T ≤ D i := le_inf ht h
  have he : res (f.preimage_mono (k i)) w = s i := hw i
  have hh := congrArg (res (f.preimage_mono u)) he
  rw [← RingHom.comp_apply, ← openCoefficientRestriction_trans] at hh
  exact hh.trans (portion_res F p a f z (l i) (k i) u)

theorem pair_open (w : Γ(Y, f ⁻¹ᵁ C)) (hw : ProductOff F p a f z w) :
    Y.basicOpen w ≤ f ⁻¹ᵁ live F p a ⊓ away z := by
  intro x hx
  have hx' := Y.basicOpen_le w hx
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp ((A).covers.symm ▸ Opens.mem_top (f x))
  let k : C ⊓ O i ≤ C := inf_le_left
  let l : C ⊓ O i ≤ O i := inf_le_right
  have hm : x ∈ Y.basicOpen (res (f.preimage_mono k) w) := by
    change x ∈ Y.basicOpen (Y.presheaf.map (homOfLE (f.preimage_mono k)).op w)
    rw [Scheme.basicOpen_res]
    exact ⟨⟨hx',hi⟩,hx⟩
  rw [hw i _ l k,portion,Scheme.basicOpen_mul,← Scheme.preimage_basicOpen,value_open] at hm
  exact ⟨off_live F p a l k hm.1,hm.2.2⟩

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split
