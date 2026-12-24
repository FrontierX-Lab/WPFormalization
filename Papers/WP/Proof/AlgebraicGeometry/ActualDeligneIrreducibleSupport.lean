import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneIntegralVanishing

/-! The obstruction cannot be supported on a full component through
its pole. Such a component would be both open and closed. -/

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

local notation "H" => actualStableCanonicalLogarithmicLine_arbitraryBase F
local notation "o" => IsLocalRing.closedPoint K
local notation "one" => WP.Geometry.SectionConormal.unit

theorem affine_component (hV : IsAffineOpen V) [IsDomain Γ(X, V)]
    (L : Set X) (hl : L ∈ irreducibleComponents (X)) {x : X} (hx : x ∈ V) (hx' : x ∈ L) :
    (V : Set X) ⊆ L := by
  have hv : IsIrreducible (V : Set X) := by
    rw [← hV.range_fromSpec, ← Set.image_univ]
    apply IsIrreducible.image _ _ hV.fromSpec.continuous.continuousOn
    exact (irreducibleSpace_def _).mp inferInstance
  have hs : L ⊆ closure (V : Set X) := by
    intro z hz
    by_contra h
    obtain ⟨t,ht,ht',ht''⟩ := hl.1.2 _ _ V.isOpen isClosed_closure.isOpen_compl
      ⟨x,hx',hx⟩ ⟨z,hz,h⟩
    exact ht'' (subset_closure ht')
  exact subset_closure.trans (hl.2 hv.closure hs)

variable [IsAlgClosed K] [CharZero K]

theorem support_contradiction (hp : p ≫ q = 𝟙 _) (hr : 2 < 2 * g + n) (hr' : 0 < r)
    (b : pointed F p (r + 1) ⟶ canonical F) (hb : b ≠ 0) (L : Set X)
    (hl : L ∈ irreducibleComponents (X)) (hx : p o ∈ L)
    (hs : L ⊆ (live F p (b ≫ includeCanonical F) : Set X)) : False := by
  let t := b ≫ includeCanonical F
  have ht : t ≠ 0 := include_ne_zero F p b hb
  obtain ⟨i,V,hV,hx',hd,h,s,hu⟩ := integral_exception F p t hr hr' ht
  have hh : (live F p t : Set X) ⊆ L :=
    live_subset F p t hr hr' h s hu hx' L (isClosed_of_mem_irreducibleComponents L hl)
      (affine_component F hV L hl hx' hx)
  let _ : Nonempty ↥(X) := ⟨p o⟩
  let _ := actualFieldScheme_connected_of_groundConstants_surjective q
    (stable_fibre F).constants.surjective
  have hc : IsClopen L := ⟨isClosed_of_mem_irreducibleComponents L hl,by
    rw [show L = (live F p t : Set X) from Set.Subset.antisymm hs hh]
    exact (live F p t).isOpen⟩
  have he := hc.eq_univ hl.1.1
  have hi : IrreducibleSpace ↥(X) := (irreducibleSpace_def _).mpr
    (show IsIrreducible (Set.univ : Set X) from he ▸ hl.1)
  let _ : IsIntegral (X) :=
    (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr ⟨hi,stable_reduced F⟩
  have hn : n = 0 := by
    by_contra hn
    let j : Fin n := ⟨0,Nat.pos_of_ne_zero hn⟩
    apply live_no_mark F p b j
    exact hs (he.ge (Set.mem_univ _))
  exact ht (integral_vanish F p t hp (by omega) hr hr')

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split
