import Papers.WP.Proof.AlgebraicGeometry.ActualDelignePointEndomorphism
import Papers.WP.Proof.AlgebraicGeometry.ActualPrincipalCartierPointChart

/-! A nonzero obstruction makes the point ideal principal with a
non-zero-divisor as generator in a neighbourhood of the point. -/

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

variable {r : ℕ} (a : pointed F p (r + 1) ⟶ power F 1)

theorem point_cartier (h : V ≤ O i) (s : Γ(pointed F p (r + 1),V))
    (hu : IsUnit (read F p a h s)) :
    IsRegular (read F p (inc F p (r + 1)) h s) ∧
    RingHom.ker (p.app V).hom = Ideal.span {read F p (inc F p (r + 1)) h s} := by
  let f := read F p (inc F p (r + 1)) h
  let w := read F p a h
  have hl : IsLeftRegular (f s) := by
    intro x y he
    have hf : x • s = y • s := by
      apply read_inj F p h
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm x, mul_comm y]
      exact he
    have hh := congrArg w hf
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm x, mul_comm y] at hh
    exact hu.mul_left_cancel hh
  refine ⟨⟨hl, ?_⟩,le_antisymm ?_ ?_⟩
  · intro x y he
    apply hl
    change f s * x = f s * y
    rw [mul_comm _ x, mul_comm _ y]
    exact he
  · intro z hz
    obtain ⟨t,ht⟩ := coeff_lift F p (e := r + 1) h z hz
    have hcross := cross F p a h s t
    rw [ht] at hcross
    obtain ⟨v,hv⟩ := hu
    refine Ideal.mem_span_singleton.mpr ⟨w t * (↑(v⁻¹) : Γ(X,V)), ?_⟩
    calc
      z = z * w s * (↑(v⁻¹) : Γ(X,V)) := by
        change z = z * read F p a h s * _
        rw [← hv, mul_assoc, Units.mul_inv, mul_one]
      _ = _ := by
        dsimp only [w]
        rw [hcross]
        ac_rfl
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact coeff_zero F p h s

theorem shrink_unit (h : V ≤ O i) (s : Γ(pointed F p (r + 1),V))
    (hu : IsUnit (read F p a h s)) (l : T ≤ V) :
    IsUnit (read F p a (l.trans h) (openModuleRestriction _ l s)) := by
  rw [shrink]
  exact hu.map (res l)

theorem exceptional [IsAlgClosed K] [CharZero K] (hr : 2 < 2 * g + n)
    (hr' : 0 < r) (ha : a ≠ 0) :
    ∃ i, ∃ (V : (X).Opens) (_ : IsAffineOpen V) (_ : p (IsLocalRing.closedPoint K) ∈ V)
      (h : V ≤ O i) (s : Γ(pointed F p (r + 1),V)), IsUnit (read F p a h s) := by
  have h : ¬ Preserves F p a := fun h => ha (preserves_zero F p a hr hr' h)
  unfold Preserves at h
  push Not at h
  obtain ⟨i,T,k,t,ht⟩ := h
  let u := read F p a k t
  have hp : p (IsLocalRing.closedPoint K) ∈ (X).basicOpen u := by
    by_contra hm
    apply ht
    apply isNilpotent_iff_eq_zero.mp
    apply ((pt K).isNilpotent_iff_basicOpen_eq_bot_of_isCompact (Set.toFinite _).isCompact _).mpr
    rw [← Scheme.preimage_basicOpen]
    apply bot_unique
    intro z hz
    have he : z = IsLocalRing.closedPoint K := Subsingleton.elim _ _
    subst z
    exact (hm hz).elim
  obtain ⟨V,hV,hz,hv⟩ := Opens.isBasis_iff_nbhd.mp (X).isBasis_affineOpens hp
  let l := (X).basicOpen_le u
  let y := openModuleRestriction _ l t
  have hu : IsUnit (read F p a (l.trans k) y) := by
    dsimp only [y]
    rw [shrink]
    exact (X).toRingedSpace.isUnit_res_basicOpen u
  exact ⟨i,V,hV,hz,hv.trans (l.trans k),_,shrink_unit F p a _ y hu hv⟩

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split
