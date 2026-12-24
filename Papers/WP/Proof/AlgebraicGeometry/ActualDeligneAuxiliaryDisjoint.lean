import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneEvaluationPoint

/-! A finite forbidden locus makes a split auxiliary cut disjoint in
both orders. Reciprocity supplies the reverse nonvanishing product. -/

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


open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

local notation "G" => actualZariskiLineSectionRing_grade (opens F) (units F)
local notation "E" => actualAffineSectionRing_gradeInclusion q (opens F) (units F)
variable {l r : ℕ}



variable {F} {C : Cut F d k} {D : Cut F e l}

theorem reciprocal_apart (x : Triple F) (hc : Good C) (hd : Good D)
    (h₁ : d ≤ 4) (h₂ : e ≤ 4) (h : IsUnit (along D C)) : Apart C D := by
  obtain ⟨u⟩ := hc.columns x.two (m := d + 2) rfl (by decide) (by decide)
  obtain ⟨v⟩ := hd.columns x.two (m := e + 2) rfl (by decide) (by decide)
  obtain ⟨w⟩ := hd.columns u.frame (m := e + (d + 2)) rfl (by omega) (by omega)
  obtain ⟨z⟩ := hc.columns v.frame (m := e + (d + 2)) (by omega) (by omega) (by omega)
  refine ⟨?_,h⟩
  rw [mixed_joint u v rfl (by omega) u.frame w z] at h
  exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_right h)

attribute [local instance] Divisor.finite Divisor.reduced Divisor.closed Divisor.lft

variable [IsAlgClosed K] [CharZero K]

theorem avoid_cut (hr : 2 < 2 * g + n) (x : Triple F) (h : Good C) (hd : d ≤ 4) :
    ∃ S : Set X, S.Finite ∧ ∀ e : ℕ, 0 < e → e ≤ 4 → ∀ A' : Divisor F e,
      Disjoint S (Set.range A'.f) → Apart C A'.toCut := by
  choose a ha using actual_evaluation hr h
  refine ⟨Set.range a,Set.finite_range _,?_⟩
  intro e he hh L hl
  apply reciprocal_apart x h (L.good hr he) hd hh
  apply isUnit_iff_ne_zero.mpr
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  apply (ha i e he L.sectionValue).mp
  apply outside O U L.sectionValue (unit F) (frame_affine F) L.f (A).covers L.equation
  exact Set.disjoint_left.mp hl (Set.mem_range_self i)

theorem avoid_data (hr : 2 < 2 * g + n) {x : Triple F} (p : Data x k l)
    (hc : Good p.cubic) (hd : Good p.quad) :
    ∃ S : Set X, S.Finite ∧ ∀ (L : Divisor F 3) (M : Divisor F 2),
      Disjoint S (Set.range L.f ∪ Set.range M.f) → p.Allowed L.toCut M.toCut := by
  obtain ⟨T,hT,ht⟩ := avoid_cut hr x hc (by decide)
  obtain ⟨V,hV,hv⟩ := avoid_cut hr x hd (by decide)
  refine ⟨T ∪ V,hT.union hV,?_⟩
  intro L M h
  obtain ⟨hl,hm⟩ := Set.disjoint_union_right.mp h
  exact ⟨hc,hd,
    ht _ (by decide) (by decide) L (hl.mono_left Set.subset_union_left),
    ht _ (by decide) (by decide) M (hm.mono_left Set.subset_union_left),
    hv _ (by decide) (by decide) L (hl.mono_left Set.subset_union_right),
    hv _ (by decide) (by decide) M (hm.mono_left Set.subset_union_right)⟩

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split
