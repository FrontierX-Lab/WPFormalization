import Papers.WP.Proof.AlgebraicGeometry.ActualDelignePointNonvanishing

/-! An obstruction preserving the point ideal lowers the degree of an
ample section arbitrarily often. This forces its vanishing. -/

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

theorem read_ext (a : pointed F p e ⟶ power F m)
    (ha : ∀ i (T : (X).Opens) (h : T ≤ O i) (t : Γ(pointed F p e,T)),
      (X).basicOpen (read F p a h t) = ⊥) : a = 0 := by
  let _ := stable_reduced F
  let _ := stable_noetherian F
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro W
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  let T := W.unop
  change a.app T z = 0
  let V (j) := T ⊓ O j
  have hv : T ≤ iSup V := by
    intro x hx
    obtain ⟨j,hj⟩ := Opens.mem_iSup.mp ((A).covers.symm ▸ Opens.mem_top x)
    exact Opens.mem_iSup.mpr ⟨j,hx,hj⟩
  let G := (affineGroundModuleSheafFunctor q).obj (power F m)
  apply G.eq_of_locally_eq' V T (fun i => homOfLE inf_le_left) hv
  intro i
  let l : V i ≤ T := inf_le_left
  let h : V i ≤ O i := inf_le_right
  change openModuleRestriction _ l (a.app T z) = openModuleRestriction (power F m) l 0
  have he : a.app (V i) (openModuleRestriction _ l z) =
      openModuleRestriction _ l (a.app T z) :=
    PresheafOfModules.naturality_apply a.val (homOfLE l).op z
  rw [← he, map_zero]
  apply (coord F m h).injective
  rw [map_zero]
  apply isNilpotent_iff_eq_zero.mp
  apply ((X).isNilpotent_iff_basicOpen_eq_bot_of_isCompact (NoetherianSpace.isCompact _) _).mpr
  exact ha i _ h _

variable {r : ℕ} (a : pointed F p (r + 1) ⟶ power F 1)

theorem descend_zero (h : T ≤ O i) (t : Γ(pointed F p (r + 1),T))
    {x : X} (hx : x ∈ (X).basicOpen (read F p a h t)) (ha : Preserves F p a)
    (l : ℕ) (b : Sections F (l * r)) (hb : Passes F p b) (hy : x ∈ nv b) : False := by
  revert b
  induction l with
  | zero =>
    rw [Nat.zero_mul]
    intro b hb hy
    rw [zero_constant F p b hb] at hy
    exact hy
  | succ l ih =>
    rw [Nat.succ_mul]
    intro b hb hy
    obtain ⟨c,hc,hx',_⟩ := lower_at F p a h t hx b hb hy
    exact ih c (hc ha) hx'

variable [IsAlgClosed K] [CharZero K] (hr : 2 < 2 * g + n)
include hr

theorem basis (hr' : 0 < r) {x : X} (hx : x ∈ T) :
    ∃ l, ∃ s : Sections F (l * r), x ∈ nv s ∧ nv s ≤ T := by
  let _ : IsProper q := F.prestable.proper
  let _ : (X).IsSeparated := ⟨by rw [← terminal.comp_from (q)]; infer_instance⟩
  have h (i j : Fin (A).size) : IsAffineOpen ((⊤ : (X).Opens) ⊓ (O i ⊓ O j)) := by
    rw [top_inf_eq]
    exact ((A).opens i).property.inf ((A).opens j).property
  obtain ⟨l,_,_,s,hs,hl⟩ := actualZariskiLinePowerSections_basis_of_affinePositiveSubcover
    O U (frame_affine F) h (unit F) q (positive_cover F hr) 1 hx
  obtain ⟨b,hb⟩ := multiple F s hr'
  exact ⟨l,b,by rw [hb]; exact hs,by rw [hb]; exact hl⟩

theorem preserves_zero (hr' : 0 < r) (ha : Preserves F p a) : a = 0 := by
  apply read_ext F p
  intro j D h t
  apply bot_unique
  intro x hx
  obtain ⟨l,b,hy,hl⟩ := basis F hr hr' (T := (X).basicOpen (read F p a h t)) hx
  have hb : Passes F p b := by
    apply (passes_iff F p b).mpr
    intro hz
    have hm : IsLocalRing.closedPoint K ∈ (pt K).basicOpen (p.app D (read F p a h t)) := by
      rw [← Scheme.preimage_basicOpen]
      exact hl hz
    rw [ha, Scheme.basicOpen_zero] at hm
    exact hm
  exact (descend_zero F p a h t hx ha l b hb hy).elim

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split
