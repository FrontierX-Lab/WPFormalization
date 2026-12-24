import Papers.WP.Proof.AlgebraicGeometry.ActualDelignePointCartier

/-! An affine integral neighbourhood of a principal regular rational point. -/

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

open scoped nonZeroDivisors

theorem domain_open {R : Type} [CommRing R] [IsNoetherianRing R]
    (m : Ideal R) [m.IsPrime] {t : R} (h : IsRegular t) (he : m = Ideal.span {t}) :
    ∃ u ∉ m, ∀ (S : Type) [CommRing S] [Algebra R S] [IsLocalization.Away u S], IsDomain S := by
  obtain ⟨P,hP,hl⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ m)
  have hp : P.IsPrime := hP.1.1
  have hn : t ∉ P := fun hz =>
    Set.disjoint_left.mp (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hP)
      hz h.mem_nonZeroDivisors
  have hd : P ≤ m • P := by
    intro x hx
    have hxm := hl hx
    rw [he, Ideal.mem_span_singleton] at hxm
    obtain ⟨w,rfl⟩ := hxm
    rw [he]
    exact Ideal.mem_span_singleton_mul.mpr ⟨w,(hp.mem_or_mem hx).resolve_left hn,rfl⟩
  obtain ⟨u,hu,hz⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    m P (IsNoetherian.noetherian P) hd
  have hm : u ∉ m := by
    intro hu'
    have ho := m.sub_mem hu' hu
    rw [sub_sub_cancel] at ho
    exact (inferInstance : m.IsPrime).ne_top ((Ideal.eq_top_iff_one _).mpr ho)
  refine ⟨u,hm,?_⟩
  intro S _ _ _
  have huP : u ∉ P := fun hh => hm (hl hh)
  have hp' := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers u) S P hp
    ((Ideal.disjoint_powers_iff_notMem_of_isPrime u).mpr huP)
  have hx : P.map (algebraMap R S) = ⊥ := by
    rw [Ideal.map_eq_bot_iff_le_ker]
    intro x hxx
    apply RingHom.mem_ker.mpr
    apply (IsLocalization.Away.algebraMap_isUnit (S := S) u).mul_left_cancel
    rw [mul_zero, ← map_mul, show u * x = 0 from hz x hxx, map_zero]
  rw [hx] at hp'
  let _ : Nontrivial S := ⟨0,1,fun he => hp'.ne_top
    ((Ideal.eq_top_iff_one _).mpr (show (1 : S) = 0 from he.symm))⟩
  let _ : NoZeroDivisors S := ⟨fun h => hp'.mem_or_mem h⟩
  exact NoZeroDivisors.to_isDomain S

theorem point_open (s : Γ(X, V)) :
    p (IsLocalRing.closedPoint K) ∈ (X).basicOpen s ↔ s ∉ RingHom.ker (p.app V).hom := by
  constructor
  · intro hx h
    have hm : IsLocalRing.closedPoint K ∈ (pt K).basicOpen (p.app V s) := by
      rw [← Scheme.preimage_basicOpen]
      exact hx
    change p.app V s = 0 at h
    rw [h, Scheme.basicOpen_zero] at hm
    exact hm
  · intro h
    by_contra hm
    apply h
    change p.app V s = 0
    apply isNilpotent_iff_eq_zero.mp
    apply ((pt K).isNilpotent_iff_basicOpen_eq_bot_of_isCompact (Set.toFinite _).isCompact _).mpr
    rw [← Scheme.preimage_basicOpen]
    apply bot_unique
    intro z hz
    have he : z = IsLocalRing.closedPoint K := Subsingleton.elim _ _
    subst z
    exact (hm hz).elim

theorem integral_exception [IsAlgClosed K] [CharZero K] {r : ℕ}
    (a : pointed F p (r + 1) ⟶ power F 1) (hr : 2 < 2 * g + n)
    (hr' : 0 < r) (ha : a ≠ 0) :
    ∃ i, ∃ (V : (X).Opens) (_ : IsAffineOpen V) (_ : p (IsLocalRing.closedPoint K) ∈ V)
      (_ : IsDomain Γ(X,V)) (h : V ≤ O i) (s : Γ(pointed F p (r + 1),V)),
        IsUnit (read F p a h s) := by
  let _ := stable_noetherian F
  obtain ⟨i,V,hV,hz,h,s,hu⟩ := exceptional F p a hr hr' ha
  have ht : p ⁻¹ᵁ V = ⊤ := by
    apply top_unique
    intro x _
    rw [Subsingleton.elim x (IsLocalRing.closedPoint K)]
    exact hz
  let _ : IsDomain Γ(pt K,p ⁻¹ᵁ V) := by rw [ht]; infer_instance
  let _ : IsNoetherianRing Γ(X,V) := IsLocallyNoetherian.component_noetherian ⟨V,hV⟩
  let _ : (RingHom.ker (p.app V).hom).IsPrime := RingHom.ker_isPrime _
  obtain ⟨hh,he⟩ := point_cartier F p a h s hu
  obtain ⟨u,hm,hl⟩ := domain_open _ hh he
  let l := (X).basicOpen_le u
  let _ := hV.isLocalization_basicOpen u
  exact ⟨i,_,hV.basicOpen u,(point_open F p u).mpr hm,hl _,l.trans h,_,
    shrink_unit F p a h s hu l⟩

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split
