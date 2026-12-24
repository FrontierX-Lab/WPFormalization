import Papers.WP.Proof.AlgebraicGeometry.ActualDelignePointKernelGeneration

/-! The original point kernel in logarithmic frames on arbitrary subopens. -/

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

private theorem diag' (i : Fin (A).size) : openCoefficientRestriction
    (show opens F i ≤ opens F i ⊓ opens F i from le_inf le_rfl le_rfl) (units F i i ^ e) = 1 := by
  rw [map_pow, units, actualOpenFrameTransition_diagonal (opens F) (A).frame, one_pow]

private theorem cocycle' (i j k : Fin (A).size) :
    let V := opens F i ⊓ (opens F j ⊓ opens F k)
    openCoefficientRestriction (show V ≤ opens F i ⊓ opens F j from
      le_inf inf_le_left (inf_le_right.trans inf_le_left)) (units F i j ^ e) *
      openCoefficientRestriction (show V ≤ opens F j ⊓ opens F k from inf_le_right)
        (units F j k ^ e) =
    openCoefficientRestriction (show V ≤ opens F i ⊓ opens F k from
      le_inf inf_le_left (inf_le_right.trans inf_le_right)) (units F i k ^ e) := by
  simp only [units, map_pow, ← mul_pow]
  rw [actualOpenFrameTransition_cocycle (opens F) (A).frame i j k inf_le_left
    (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right)]

def coord (m : ℕ) (h : V ≤ O i) : Γ(power F m, V) ≃ₗ[Γ(X, V)] Γ(X, V) :=
  actualZariskiGluedLine_sectionFrame O (fun a b => U a b ^ m) (diag' F) (cocycle' F) h

def read (a : pointed F p e ⟶ power F m) (h : V ≤ O i) :
    Γ(pointed F p e, V) →ₗ[Γ(X, V)] Γ(X, V) :=
  (coord F m h).toLinearMap.comp (a.val.app (op V)).hom

abbrev inc (e : ℕ) : pointed F p e ⟶ power F e := kernel.ι (test F p e)

theorem compatible (a : pointed F p e ⟶ power F m) (h : V ≤ O i) (l : V ≤ O j)
    (t : Γ(pointed F p e, V)) :
    read F p a h t = res (le_inf h l) (U i j ^ m) * read F p a l t :=
  actualZariskiGluedLine_sectionFrame_transition O (fun a b => U a b ^ m)
    (diag' F) (cocycle' F) h l (a.app V t)

theorem shrink (a : pointed F p e ⟶ power F m) (h : V ≤ O i) (l : T ≤ V)
    (t : Γ(pointed F p e, V)) :
    read F p a (l.trans h) (openModuleRestriction _ l t) = res l (read F p a h t) := by
  have ha : a.app T (openModuleRestriction _ l t) = openModuleRestriction _ l (a.app V t) :=
    PresheafOfModules.naturality_apply a.val (homOfLE l).op t
  change coord F m (l.trans h) (a.app T (openModuleRestriction _ l t)) = _
  rw [ha]
  exact actualZariskiGluedLine_sectionFrame_restrict O (fun a b => U a b ^ m)
    (diag' F) (cocycle' F) h l (a.app V t)

theorem read_inj (h : V ≤ O i) :
    Function.Injective (read F p (inc F p e) h) := by
  intro x y he
  exact (ModuleCat.mono_iff_injective ((WP.Geometry.SectionConormal.sections V).map
    (kernel.ι (test F p e)))).mp inferInstance ((coord F e h).injective he)

theorem point_res (l : T ≤ V) (x : Γ(X, V)) :
    p.app T (res l x) = res (p.preimage_mono l) (p.app V x) :=
  ConcreteCategory.congr_hom (p.naturality (homOfLE l).op) x

theorem coeff_zero (h : V ≤ O i) (s : Γ(pointed F p e, V)) :
    p.app V (read F p (inc F p e) h s) = 0 := by
  let t := (inc F p e).app V s
  have he : p.app (V ⊓ O i) (t.val i) = 0 :=
    congrArg (fun z => z.val i) (kernel_zero (test F p e) V s)
  change p.app V (res (le_inf le_rfl h) (t.val i)) = 0
  rw [point_res, he, map_zero]

theorem coeff_lift (h : V ≤ O i) (r : Γ(X, V)) (hr : p.app V r = 0) :
    ∃ s : Γ(pointed F p e, V), read F p (inc F p e) h s = r := by
  let a := (coord F e h).symm r
  have ha : (test F p e).app V a = 0 := by
    apply Subtype.ext
    funext j
    let k : V ⊓ O j ≤ O j ⊓ O i := le_inf inf_le_right (inf_le_left.trans h)
    change p.app (V ⊓ O j) (res k (U j i ^ e) * res inf_le_left r) = 0
    rw [map_mul, point_res F p inf_le_left r, hr, map_zero, mul_zero]
  obtain ⟨s,hs⟩ := kernel_at (test F p e) V a ha
  change (inc F p e).app V s = a at hs
  refine ⟨s, ?_⟩
  change coord F e h ((inc F p e).app V s) = r
  rw [hs]
  exact (coord F e h).apply_symm_apply r

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split
