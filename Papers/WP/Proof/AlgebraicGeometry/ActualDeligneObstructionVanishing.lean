import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneComponentSection

/-! Vanishing of the original obstruction for every stable pointed
geometric curve and every power at least two. -/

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


variable [IsReduced F.prestable.curve] [IsNoetherian F.prestable.curve]
    [CharZero K] [IsProper F.prestable.projection]
    (w : Fin (m + 1) ≃ IrreducibleComponent F.prestable.curve) (l : Fin (m + 1))

local notation "o" => IsLocalRing.closedPoint K
local notation "N" => actualIntegralSchemeNormalization (actualReducedCurveComponent (w l))
local notation "ι" => actualReducedCurveComponentι (w l)
local notation "ν" => actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (w l))
local notation "v" => componentMap F w l
local notation "π" => componentProjection F w l

variable [IsAlgClosed K]

set_option maxHeartbeats 2200000 in
-- Compare the original point ideal, its Cartesian lift, and the normalized logarithmic line.
theorem component_contradiction (hp : p ≫ q = 𝟙 _) (hr : 2 < 2 * g + n) (hr' : 0 < r)
    (b : pointed F p (r + 1) ⟶ canonical F) (hb : b ≠ 0)
    (y : pt K ⟶ N) (hc : IsPullback y (𝟙 _) v p) : False := by
  let _ : IsClosedImmersion p := isClosedImmersion_of_comp_eq_id q p hp
  let _ : IsFinite v := component_finite F w l
  have hcomp : y ≫ v = p := hc.w.trans (Category.id_comp _)
  have hy : y ≫ π = 𝟙 _ := by
    rw [show π = v ≫ q from (Category.assoc (ν) (ι) (q)).symm,← Category.assoc,hcomp,hp]
  let P := actualNormalizedComponentPrestableFieldFibre q w l
    (actualStableGeometricFamily_atWorstNodal F)
  let _ : IsProper π := P.proper
  let _ : IsClosedImmersion y := isClosedImmersion_of_comp_eq_id (π) y hy
  obtain ⟨z,hn,hg⟩ := component_section F w l hr hr' y hy
  let t := b ≫ includeCanonical F
  have ht : t ≠ 0 := include_ne_zero F p b hb
  obtain ⟨i,V,hV,hx,h,s,hu⟩ := exceptional F p t hr hr' ht
  have hs := (component_covered F p t v z y hc (π) hy P hV hx h s hu hn hg).1
  apply support_contradiction F p hp hr hr' b hb (w l).val (w l).property
  · rw [← component_range F w l,← hcomp,Scheme.Hom.comp_apply]
    exact Set.mem_range_self _
  · rw [← component_range F w l]
    exact hs

omit [IsReduced F.prestable.curve] [AlgebraicGeometry.IsNoetherian F.prestable.curve]
    [IsProper F.prestable.projection] in
theorem point_vanishing (hp : p ≫ q = 𝟙 _) (hr : 2 < 2 * g + n) (hr' : 0 < r) :
    Subsingleton (pointed F p (r + 1) ⟶ canonical F) := by
  let _ := stable_reduced F
  let _ := stable_noetherian F
  let _ : IsProper q := F.prestable.proper
  let J := IrreducibleComponent (X)
  let _ : Finite J := (NoetherianSpace.finite_irreducibleComponents (α := ↥(X))).to_subtype
  let _ : Nonempty J := ⟨⟨irreducibleComponent (p o),
    irreducibleComponent_mem_irreducibleComponents (p o)⟩⟩
  let _ : Fintype J := Fintype.ofFinite J
  obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt (Fintype.card_pos (α := J)))
  let e := (finCongr hd.symm).trans (Fintype.equivFin J).symm
  have hz (b : pointed F p (r + 1) ⟶ canonical F) : b = 0 := by
    by_contra hb
    have hs := (obstruction_location F p hr hr' hp b hb).1
    obtain ⟨j,y,hc⟩ := lift_component F p e hs
    exact component_contradiction F p e j hp hr hr' b hb y hc
  exact ⟨fun a b => (hz a).trans (hz b).symm⟩

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split
