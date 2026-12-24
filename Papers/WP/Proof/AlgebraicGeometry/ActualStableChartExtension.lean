import Papers.WP.Proof.AlgebraicGeometry.ActualStableAtlasCriterion

/-! Formulate a small-extension problem directly on marked families. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

open WP.Geometry.Prestable
local notation "ground" => Spec (CommRingCat.of ℂ)

variable {T S W V : Scheme.{0}} {g n : ℕ} {q : T ⟶ ground} {p : S ⟶ ground}
    {G H : StableMarkedCurveFamily T g n} {F : StableMarkedCurveFamily S g n}

namespace MarkedChartSpan

variable {Z : Scheme.{0}} (C : MarkedChartSpan q p G F W)

theorem reindex_factors (z : V ⟶ W) : (C.reindex z).Factors C z :=
  ⟨rfl, rfl, pullback.fst _ _, pullback.condition, rfl, rfl⟩

theorem factors_reindex {E : MarkedChartSpan q p G F Z}
    {k : Z ⟶ V} {v : V ⟶ W} (h : E.Factors C (k ≫ v)) :
    E.Factors (C.reindex v) k := by
  obtain ⟨hl, hr, z, hz, ha, hb⟩ := h
  let w := pullback.lift z (E.projection ≫ k) (hz.trans (Category.assoc _ _ _).symm)
  refine ⟨(Category.assoc _ _ _).symm.trans hl,
    (Category.assoc _ _ _).symm.trans hr, w, pullback.lift_snd _ _ _, ?_, ?_⟩
  · exact (pullback.lift_fst_assoc _ _ _ _).trans ha
  · exact (pullback.lift_fst_assoc _ _ _ _).trans hb

variable {C}

/-- A chart on the closed part extends with its markings, and any other
extension over the same test is isomorphic over both curve targets. -/
def Extends (B : MarkedChartSpan q p G F V) : Prop :=
  ∃ L : MarkedChartSpan q p G F T, L.left = 𝟙 T ∧ B.Factors L B.left ∧
    ∀ D : MarkedChartSpan q p G F T, D.left = 𝟙 T → B.Factors D B.left → D.Factors L (𝟙 T)

/-- The intrinsic extension problem implies unique lifting of the point of
the actual universal comparison over the given test. -/
theorem lift_section (hc : C.Universal) (z : V ⟶ W)
    (h : (C.reindex z).Extends) :
    ∃! t : T ⟶ W, t ≫ C.left = 𝟙 T ∧ (z ≫ C.left) ≫ t = z := by
  obtain ⟨L, hl, hb, hu⟩ := h
  obtain ⟨t, ht, _⟩ := hc L
  have he := hc (C.reindex z)
  have hlt := ht.1.trans hl
  refine ⟨t, ⟨hlt, he.unique (hb.trans ht) (C.reindex_factors z)⟩, ?_⟩
  rintro d ⟨hd, hd'⟩
  have hw : (C.reindex z).Factors C ((z ≫ C.left) ≫ d) :=
    by
      rw [hd']
      exact C.reindex_factors z
  have hlift := hu (C.reindex d) hd (C.factors_reindex hw)
  have hd₂ : (C.reindex d).Factors C t := by
    have ha := hlift.trans ht
    rwa [Category.id_comp] at ha
  exact (hc _).unique (C.reindex_factors d) hd₂

end MarkedChartSpan
end WP.AlgebraicGeometry.MarkedCurves
