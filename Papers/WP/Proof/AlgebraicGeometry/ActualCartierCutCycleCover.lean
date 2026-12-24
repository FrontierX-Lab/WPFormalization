import Papers.WP.Proof.AlgebraicGeometry.ActualIdealSheafCutCycle
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-! A cover by actual principal Cartier equations constructs the finite cut
cycle from its affine quotient schemes, and gives the same cycle as proper
pushforward from the global ideal subscheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Set

namespace WP.AlgebraicGeometry

universe u v

variable {K : Type u} [Field K] {X : Scheme.{u}}

/-- The actual quotient by a chart equation maps onto the part of the global
ideal subscheme lying in that chart. -/
def actualIdealSheafChartMap (I : X.IdealSheafData) (U : X.affineOpens)
    (J : Ideal Γ(X, U)) (h : I.ideal U = J) :
    Spec (CommRingCat.of (Γ(X, U) ⧸ J)) ⟶ I.subscheme := by
  subst J
  exact I.subschemeCover.f U

instance (I : X.IdealSheafData) (U : X.affineOpens)
    (J : Ideal Γ(X, U)) (h : I.ideal U = J) :
    IsOpenImmersion (actualIdealSheafChartMap I U J h) := by
  subst J
  exact inferInstanceAs (IsOpenImmersion (I.subschemeCover.f U))

/-- The chart identifies the actual open inverse image of the corresponding
ambient open. -/
theorem actualIdealSheafChartMap_opensRange (I : X.IdealSheafData) (U : X.affineOpens)
    (J : Ideal Γ(X, U)) (h : I.ideal U = J) :
    (actualIdealSheafChartMap I U J h).opensRange = I.subschemeι ⁻¹ᵁ U := by
  subst J
  exact I.opensRange_subschemeCover_map U

/-- Upon inclusion in the ambient scheme the chart is the canonical quotient
map followed by the actual affine open immersion. -/
theorem actualIdealSheafChartMap_toAmbient (I : X.IdealSheafData) (U : X.affineOpens)
    (J : Ideal Γ(X, U)) (h : I.ideal U = J) :
    actualIdealSheafChartMap I U J h ≫ I.subschemeι =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ U.2.fromSpec := by
  subst J
  exact (I.subschemeCover_map_subschemeι U).trans (I.glueDataObjι_ι U)

variable {ι : Type v}

/-- The actual quotient schemes of the given Cartier equations form an open
cover of the global cut. -/
def actualCartierCutOpenCover (I : X.IdealSheafData) (U : ι → X.affineOpens)
    (t : ∀ a, Γ(X, U a)) (h : ∀ a, I.ideal (U a) = Ideal.span {t a})
    (hU : ∀ x : X, ∃ a, x ∈ (U a).1) : I.subscheme.OpenCover where
  I₀ := ι
  X a := Spec (CommRingCat.of (Γ(X, U a) ⧸ Ideal.span {t a}))
  f a := actualIdealSheafChartMap I (U a) _ (h a)
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨?_, fun a => inferInstanceAs (IsOpenImmersion (actualIdealSheafChartMap I (U a) _ _))⟩
    intro z
    obtain ⟨a, ha⟩ := hU (I.subschemeι z)
    refine ⟨a, Scheme.Hom.mem_opensRange.mp ?_⟩
    rw [actualIdealSheafChartMap_opensRange]
    exact ha

/-- A proper cut is finite over the ground field when its actual Cartier
quotient charts are finite. -/
theorem actualCartierCut_finite_of_chart_finite (I : X.IdealSheafData)
    (p : X ⟶ Spec (CommRingCat.of K)) [IsProper p] (U : ι → X.affineOpens)
    (t : ∀ a, Γ(X, U a)) (h : ∀ a, I.ideal (U a) = Ideal.span {t a})
    (hU : ∀ x : X, ∃ a, x ∈ (U a).1)
    (hfinite : ∀ a, IsFinite (actualIdealSheafChartMap I (U a) _ (h a) ≫ I.subschemeι ≫ p)) :
    IsFinite (I.subschemeι ≫ p) := by
  let C := actualCartierCutOpenCover I U t h hU
  let : LocallyQuasiFinite (I.subschemeι ≫ p) :=
    (IsZariskiLocalAtSource.iff_of_openCover (P := @LocallyQuasiFinite) C).mpr fun a => by
      let : IsFinite (C.f a ≫ I.subschemeι ≫ p) := hfinite a
      infer_instance
  exact IsFinite.of_isProper_of_locallyQuasiFinite _

/-- Extension of the actual quotient's zero cycle from one affine chart into
the ambient scheme. -/
def actualCartierChartCycle (I : X.IdealSheafData) (p : X ⟶ Spec (CommRingCat.of K))
    [IsFinite (I.subschemeι ≫ p)] (U : X.affineOpens)
    (t : Γ(X, U)) (h : I.ideal U = Ideal.span {t}) : AlgebraicCycle X ℤ :=
  let j := actualIdealSheafChartMap I U _ h
  letI : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (actualIdealSheafChartMap I U _ h))
  letI : IsClosedImmersion j := actualFiniteSchemeOpen_isClosedImmersion (I.subschemeι ≫ p) j
  actualProperCyclePushforward (j ≫ I.subschemeι)
    (actualFiniteSchemeFundamentalCycle (j ≫ I.subschemeι ≫ p))

private theorem properPushforward_apply_zero_of_not_mem_range {A B : Scheme.{u}}
    (f : A ⟶ B) [IsProper f] (c : AlgebraicCycle A ℤ) (x : B) (hx : x ∉ Set.range f) :
    actualProperCyclePushforward f c x = 0 := by
  have hp : f ⁻¹' {x} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    exact fun a ha => hx ⟨a, ha⟩
  change AlgebraicCycle.map f (fun _ => ()) (fun _ => ()) c x = _
  rw [AlgebraicCycle.map, Function.locallyFinsupp.map_apply, hp, finsum_mem_empty]

/-- The cycles from the quotient charts agree with the actual global proper
pushforward on their chart opens. -/
theorem actualCartierChartCycle_agrees (I : X.IdealSheafData) (p : X ⟶ Spec (CommRingCat.of K))
    [IsFinite (I.subschemeι ≫ p)] (U : X.affineOpens)
    (t : Γ(X, U)) (h : I.ideal U = Ideal.span {t}) (x : X) (hx : x ∈ U.1) :
    actualCartierChartCycle I p U t h x = actualFiniteClosedSubschemeCycle I.subschemeι p x := by
  let j := actualIdealSheafChartMap I U _ h
  let : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (actualIdealSheafChartMap I U _ h))
  let : IsClosedImmersion j := actualFiniteSchemeOpen_isClosedImmersion (I.subschemeι ≫ p) j
  change actualProperCyclePushforward (j ≫ I.subschemeι)
    (actualFiniteSchemeFundamentalCycle (j ≫ I.subschemeι ≫ p)) x =
      actualFiniteClosedSubschemeCycle I.subschemeι p x
  by_cases hr : x ∈ Set.range I.subschemeι
  · obtain ⟨z, rfl⟩ := hr
    have hz : z ∈ j.opensRange := by
      rw [actualIdealSheafChartMap_opensRange]
      exact hx
    obtain ⟨y, rfl⟩ := Scheme.Hom.mem_opensRange.mp hz
    let c := actualFiniteSchemeFundamentalCycle (j ≫ I.subschemeι ≫ p)
    let : IsFinite ((j ≫ I.subschemeι) ≫ p) := by
      rw [Category.assoc]
      infer_instance
    have hc : actualFiniteSchemeFundamentalCycle ((j ≫ I.subschemeι) ≫ p) = c := by
      ext z
      rfl
    have hleft : actualProperCyclePushforward (j ≫ I.subschemeι) c
        ((j ≫ I.subschemeι) y) = c y := by
      rw [← hc]
      exact actualFiniteClosedSubschemeCycle_apply (j ≫ I.subschemeι) p y
    change actualProperCyclePushforward (j ≫ I.subschemeι) c ((j ≫ I.subschemeι) y) = _
    rw [hleft, actualFiniteClosedSubschemeCycle_apply]
    exact actualFiniteSchemeFundamentalCycle_open_coefficient (I.subschemeι ≫ p) j y
  · rw [properPushforward_apply_zero_of_not_mem_range]
    · exact (properPushforward_apply_zero_of_not_mem_range I.subschemeι _ x hr).symm
    · rintro ⟨y, rfl⟩
      exact hr ⟨j y, rfl⟩

private theorem finite_range_of_finite_overField {Z : Scheme.{u}}
    (f : Z ⟶ Spec (CommRingCat.of K)) [IsFinite f] (g : Z ⟶ X) :
    (Set.range g).Finite := by
  have h : f ⁻¹' {(default : Spec (CommRingCat.of K))} = Set.univ := by
    ext z
    simp [Subsingleton.elim (f z) default]
  have hu : (Set.univ : Set Z).Finite := h ▸ f.finite_preimage_singleton default
  exact Set.image_univ ▸ hu.image g

/-- Construct the cycle by using the actual quotient on a chart containing each
ambient point. The local numbers have finite support on the global cut. -/
def actualCartierCutCycleFromCharts (I : X.IdealSheafData) (p : X ⟶ Spec (CommRingCat.of K))
    [IsFinite (I.subschemeι ≫ p)] (U : ι → X.affineOpens)
    (t : ∀ a, Γ(X, U a)) (h : ∀ a, I.ideal (U a) = Ideal.span {t a})
    (hU : ∀ x : X, ∃ a, x ∈ (U a).1) : AlgebraicCycle X ℤ where
  toFun x := actualCartierChartCycle I p (U (hU x).choose) (t (hU x).choose) (h (hU x).choose) x
  supportWithinDomain' := by simp
  supportLocallyFiniteWithinDomain' y _ := by
    refine ⟨Set.univ, Filter.univ_mem, (finite_range_of_finite_overField
      (I.subschemeι ≫ p) I.subschemeι).subset ?_⟩
    rintro x ⟨_, hx⟩
    change actualCartierChartCycle I p (U (hU x).choose) (t (hU x).choose)
      (h (hU x).choose) x ≠ 0 at hx
    rw [actualCartierChartCycle_agrees _ _ _ _ _ _ (hU x).choose_spec] at hx
    by_contra hr
    exact hx (properPushforward_apply_zero_of_not_mem_range I.subschemeι _ x hr)

set_option maxHeartbeats 800000 in
-- Elaborating the dependent chart selection and its instance arguments requires the extra budget.
/-- The actual local construction is independent of the selected chart and
computes the global proper pushforward of the actual Cartier cut. -/
theorem actualCartierCutCycleFromCharts_eq_pushforward (I : X.IdealSheafData)
    (p : X ⟶ Spec (CommRingCat.of K)) [IsFinite (I.subschemeι ≫ p)]
    (U : ι → X.affineOpens) (t : ∀ a, Γ(X, U a))
    (h : ∀ a, I.ideal (U a) = Ideal.span {t a}) (hU : ∀ x : X, ∃ a, x ∈ (U a).1) :
    actualCartierCutCycleFromCharts I p U t h hU =
      actualFiniteClosedSubschemeCycle I.subschemeι p := by
  ext x
  exact actualCartierChartCycle_agrees _ _ _ _ _ _ (hU x).choose_spec

end WP.AlgebraicGeometry
