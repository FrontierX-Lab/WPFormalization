import Papers.WP.Proof.Local.ConformalWitness.AnnulusTail.AnnulusSeparation
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed

noncomputable section
open Set Topology

namespace WP.V5.Local.ConformalWitness.AnnulusTail

open WP.External.ShortLoopStraighteningGeometry
open WP.External.ShortComplementaryRegionGeometry

variable {X : Type*} [MetricSpace X]

/-- Literal compact-annulus/actual-tail pasting, using the REAL endReparam.
The tail coordinate is r-1, with no assumed affine angular formula. -/
def annulusTailMap (f g : ClosedLoop X) (A : AnnulusBetween f g)
    (E : CuspEndBoundedBy g) : C(LoopCircle × Ici (0 : ℝ), X) where
  toFun p := if p.2.val ≤ 1 then
    A.map (p.1, ⟨min p.2.val 1, by
      constructor
      · exact le_min p.2.property zero_le_one
      · exact min_le_right _ _⟩)
    else E.map (A.endReparam p.1, ⟨max (p.2.val - 1) 0, by change 0 ≤ max (p.2.val - 1) 0; exact le_max_right _ _⟩)
  continuous_toFun := by
    have ha : Continuous (fun p : LoopCircle × Ici (0 : ℝ) =>
        A.map (p.1, ⟨min p.2.val 1, by
      constructor
      · exact le_min p.2.property zero_le_one
      · exact min_le_right _ _⟩)) := by
      apply A.map.continuous.comp
      fun_prop
    have he : Continuous (fun p : LoopCircle × Ici (0 : ℝ) =>
        E.map (A.endReparam p.1, ⟨max (p.2.val - 1) 0, by change 0 ≤ max (p.2.val - 1) 0; exact le_max_right _ _⟩)) := by
      apply E.map.continuous.comp
      fun_prop
    exact ha.if_le he (by fun_prop) continuous_const (fun p hp => by
      have hmin : (⟨min p.2.val 1, by
      constructor
      · exact le_min p.2.property zero_le_one
      · exact min_le_right _ _⟩ : unitInterval) = 1 :=
        Subtype.ext (by simp [hp])
      have hmax : (⟨max (p.2.val - 1) 0, by change 0 ≤ max (p.2.val - 1) 0; exact le_max_right _ _⟩ : Ici (0 : ℝ)) = ⟨0, by simp⟩ :=
        Subtype.ext (by simp [hp])
      rw [hmin, hmax, A.boundary_one, E.boundary])

theorem annulusTailMap_low (f g : ClosedLoop X) (A : AnnulusBetween f g)
    (E : CuspEndBoundedBy g) (p : LoopCircle × Ici (0 : ℝ)) (hp : p.2.val ≤ 1) :
    annulusTailMap f g A E p = A.map (p.1, ⟨p.2.val, p.2.property, hp⟩) := by
  simp only [annulusTailMap, ContinuousMap.coe_mk, hp, ite_true]
  congr 1
  exact Prod.ext rfl (Subtype.ext (min_eq_left hp))

theorem annulusTailMap_high (f g : ClosedLoop X) (A : AnnulusBetween f g)
    (E : CuspEndBoundedBy g) (p : LoopCircle × Ici (0 : ℝ)) (hp : 1 ≤ p.2.val) :
    annulusTailMap f g A E p = E.map (A.endReparam p.1, ⟨p.2.val - 1, by change 0 ≤ p.2.val - 1; linarith⟩) := by
  by_cases hh : p.2.val ≤ 1
  · rw [annulusTailMap_low _ _ _ _ _ hh]
    have heq : (⟨p.2.val, p.2.property, hh⟩ : unitInterval) = 1 :=
      Subtype.ext (le_antisymm hh hp)
    have heq' : (⟨p.2.val - 1, by change 0 ≤ p.2.val - 1; linarith⟩ : Ici (0 : ℝ)) = ⟨0, by simp⟩ :=
      Subtype.ext (by linarith)
    rw [heq, heq', A.boundary_one, E.boundary]
  · simp only [annulusTailMap, ContinuousMap.coe_mk, hh, ite_false]
    congr 1
    exact Prod.ext rfl (Subtype.ext (max_eq_left (by linarith)))

/-- Global injectivity follows from the PROVED annulus/tail separation. -/
theorem annulusTailMap_injective (f g : ClosedLoop X) (A : AnnulusBetween f g)
    (E : CuspEndBoundedBy g) (hdis : Disjoint f.trace (range E.map)) :
    Function.Injective (annulusTailMap f g A E) := by
  intro p q h
  by_cases hp : p.2.val < 1
  · rw [annulusTailMap_low _ _ _ _ _ hp.le] at h
    by_cases hq : q.2.val < 1
    · rw [annulusTailMap_low _ _ _ _ _ hq.le] at h
      have hh := A.injective h
      apply Prod.ext
      · exact congrArg (fun r : LoopCircle × unitInterval => r.1) hh
      · exact Subtype.ext (congrArg (fun r : LoopCircle × unitInterval => r.2.val) hh)
    · rw [annulusTailMap_high _ _ _ _ _ (le_of_not_gt hq)] at h
      exact False.elim (annulus_below_avoids_end f g A E hdis p.1
        ⟨p.2.val, p.2.property, hp.le⟩ hp ⟨_, h.symm⟩)
  · rw [annulusTailMap_high _ _ _ _ _ (le_of_not_gt hp)] at h
    by_cases hq : q.2.val < 1
    · rw [annulusTailMap_low _ _ _ _ _ hq.le] at h
      exact False.elim (annulus_below_avoids_end f g A E hdis q.1
        ⟨q.2.val, q.2.property, hq.le⟩ hq ⟨_, h⟩)
    · rw [annulusTailMap_high _ _ _ _ _ (le_of_not_gt hq)] at h
      have hh := E.closedEmbedding.injective h
      apply Prod.ext
      · exact A.endReparam.injective (congrArg (fun r : LoopCircle × Ici (0 : ℝ) => r.1) hh)
      · apply Subtype.ext
        have ht := congrArg (fun r => r.2.val) hh
        linarith

/-- Closedness is proved on arbitrary closed sets by the actual compact
initial strip and the original closed tail. The source is NOT compact. -/
theorem annulusTailMap_isClosedEmbedding (f g : ClosedLoop X) (A : AnnulusBetween f g)
    (E : CuspEndBoundedBy g) (hdis : Disjoint f.trace (range E.map)) :
    IsClosedEmbedding (annulusTailMap f g A E) := by
  let G := annulusTailMap f g A E
  let back : LoopCircle × Ici (0 : ℝ) → LoopCircle × Ici (0 : ℝ) :=
    fun w => (A.endReparam.symm w.1, ⟨w.2.val + 1, by
      change 0 ≤ w.2.val + 1; exact add_nonneg w.2.property zero_le_one⟩)
  have hb : Continuous back := by fun_prop
  have hback (w : LoopCircle × Ici (0 : ℝ)) : G (back w) = E.map w := by
    rw [annulusTailMap_high f g A E (back w) (by
      change 1 ≤ w.2.val + 1; exact le_add_of_nonneg_left w.2.property)]
    congr 1
    apply Prod.ext
    · exact A.endReparam.apply_symm_apply w.1
    · apply Subtype.ext
      change w.2.val + 1 - 1 = w.2.val
      ring
  have hclosed : IsClosedMap G := by
    intro S hS
    let K : Set (LoopCircle × Ici (0 : ℝ)) :=
      (fun p : LoopCircle × Ici (0 : ℝ) => (p.1, p.2.val)) ⁻¹' (univ ×ˢ Icc (0 : ℝ) 1)
    have hj : IsClosedEmbedding (fun p : LoopCircle × Ici (0 : ℝ) => (p.1, p.2.val)) :=
      IsClosedEmbedding.id.prodMap isClosed_Ici.isClosedEmbedding_subtypeVal
    have hK : IsCompact K := hj.isCompact_preimage (isCompact_univ.prod isCompact_Icc)
    have hmem (p : LoopCircle × Ici (0 : ℝ)) : p ∈ K ↔ p.2.val ≤ 1 := by
      change (p.1 ∈ univ ∧ (0 : ℝ) ≤ p.2.val ∧ p.2.val ≤ 1) ↔ _
      simp only [mem_univ, true_and, and_iff_right_iff_imp]
      exact fun _ => p.2.property
    have hfirst : IsClosed (G '' (S ∩ K)) :=
      ((hK.inter_left hS).image G.continuous).isClosed
    have htail : IsClosed (E.map '' (back ⁻¹' S)) :=
      E.closedEmbedding.isClosedMap _ (hS.preimage hb)
    have heq : G '' S = G '' (S ∩ K) ∪ E.map '' (back ⁻¹' S) := by
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        by_cases hpl : p.2.val ≤ 1
        · exact Or.inl ⟨p, ⟨hp, (hmem p).mpr hpl⟩, rfl⟩
        · let w : LoopCircle × Ici (0 : ℝ) :=
            (A.endReparam p.1, ⟨p.2.val - 1, by
              change 0 ≤ p.2.val - 1; linarith⟩)
          have hw : back w = p := by
            apply Prod.ext
            · exact A.endReparam.symm_apply_apply p.1
            · apply Subtype.ext
              change p.2.val - 1 + 1 = p.2.val
              ring
          refine Or.inr ⟨w, ?_, ?_⟩
          · change back w ∈ S
            rw [hw]
            exact hp
          · exact (hback w).symm.trans (congrArg G hw)
      · rintro (⟨p, hp, rfl⟩ | ⟨w, hw, rfl⟩)
        · exact ⟨p, hp.1, rfl⟩
        · exact ⟨back w, hw, hback w⟩
    exact heq.symm ▸ hfirst.union htail
  exact IsClosedEmbedding.of_continuous_injective_isClosedMap G.continuous
    (annulusTailMap_injective f g A E hdis) hclosed

/-- Full actual end geometry after pasting the compact annulus onto the SAME
proper closed tail; every original normal record field is now proved. -/
def gluedCuspEnd [ChartedSpace (ℝ × ℝ) X]
    (f g : ClosedLoop X) (A : AnnulusBetween f g) (E : CuspEndBoundedBy g)
    (hdis : Disjoint f.trace (range E.map)) : CuspEndBoundedBy f :=
  cuspEnd_of_closedCylinder f (annulusTailMap f g A E)
    (annulusTailMap_isClosedEmbedding f g A E hdis) (fun z => by
      rw [annulusTailMap_low f g A E (z, ⟨0, by simp⟩) (by change (0 : ℝ) ≤ 1; norm_num)]
      exact A.boundary_zero z)

end WP.V5.Local.ConformalWitness.AnnulusTail
