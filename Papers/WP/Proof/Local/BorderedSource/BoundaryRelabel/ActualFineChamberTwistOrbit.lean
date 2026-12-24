import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualFineTreeRetwist
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualFineRetwistWallOrbit
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualMarkedTwistAdd
import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.ActualAxialPeripheralReduction

/-! In the actual fine cut, chamber conjugacy leaves one real relative
translation per original cuff. Genuine physical twists remove those
relative translations on the literal lifted dual tree. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Local.BorderedSource WP.V5.Local.Statements
open WP.V5.Local.BasedCarrier
open WP.V5.RootedHolonomy.PositiveFrame (project)
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification

variable {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
  (E : ReferencePants R P g)

local notation "I" => Fin (pantsDimension g n)
local notation "Γ" => R.val
local notation "A" => E.axis
local notation "V" => Vertex Γ A
local notation "T" => dualGraph Γ A
local notation "C" i:max => original_singleton_cut_collapse Γ A i

/-- A genuine PSL conjugator on each original fine stabilizer, with the
literal actions of both marked representations under deck translation. -/
structure OriginalFineChamberConjugators (ρ σ : Representation R) where
  frame : V → PSL2
  on_stabilizer : ∀ v (b : Deck Γ), b • v = v →
    σ.hom b = frame v * ρ.hom b * (frame v)⁻¹
  on_translate : ∀ (b : Deck Γ) v,
    frame (b • v) = σ.hom b * frame v * (ρ.hom b)⁻¹

/-- Uniqueness of each genuine chamber conjugator forces its physical
covariance under every original deck translation. -/
theorem original_fine_chamber_conjugators_of_unique (ρ σ : Representation R)
    (h : ∀ v : V, ∃! c : PSL2, ∀ (b : Deck Γ), b • v = v →
      σ.hom b = c * ρ.hom b * c⁻¹) : Nonempty (OriginalFineChamberConjugators E ρ σ) := by
  classical
  choose c hc hUnique using h
  refine ⟨⟨c, hc, ?_⟩⟩
  intro d v
  symm
  apply hUnique (d • v)
  intro b hb
  let a : Deck Γ := d⁻¹ * b * d
  have ha : a • v = v := by
    rw [show a = d⁻¹ * (b * d) by simp [a, mul_assoc], mul_smul, mul_smul, hb, inv_smul_smul]
  have he := hc v a ha
  have hm₀ : σ.hom b = σ.hom d * σ.hom a * (σ.hom d)⁻¹ := by
    simp only [a, map_mul, map_inv]
    group
  have hm₁ : ρ.hom b = ρ.hom d * ρ.hom a * (ρ.hom d)⁻¹ := by
    simp only [a, map_mul, map_inv]
    group
  calc
    σ.hom b = σ.hom d * σ.hom a * (σ.hom d)⁻¹ := hm₀
    _ = (σ.hom d * c v * (ρ.hom d)⁻¹) * ρ.hom b *
        (σ.hom d * c v * (ρ.hom d)⁻¹)⁻¹ := by
      rw [he, hm₁]
      group

private theorem signed_translation_of_axial_frame_commutant
    (Q : SL(2, ℝ)) (ell : ℝ) (hEll : 0 < ell) (c : PSL2)
    (h : physicalAxisTranslation Q ell = c * physicalAxisTranslation Q ell * c⁻¹) :
    ∃ t : ℝ, c = physicalAxisTranslation Q t := by
  let q := project Q
  let a : PSL2 := (diagonal ell : SL(2, ℝ))
  let u := q⁻¹ * c * q
  have hFrame (s : ℝ) : physicalAxisTranslation Q s = q * (diagonal s : PSL2) * q⁻¹ := by
    change project (Q * diagonal s * Q⁻¹) = _
    rw [map_mul, map_mul, map_inv]
    rfl
  rw [hFrame] at h
  have hu : a = u * a * u⁻¹ := by
    calc
      a = q⁻¹ * (q * a * q⁻¹) * q := by group
      _ = _ := by rw [show q * a * q⁻¹ = c * (q * a * q⁻¹) * c⁻¹ from h]; dsimp [u]; group
  obtain ⟨t, ht⟩ := exists_projective_axial_frame_translation ell hEll u hu
  refine ⟨t, ?_⟩
  rw [hFrame, ← ht]
  dsimp [u]
  group

/-- Two noncommuting actual axial words have trivial common projective
centralizer, including elements outside the original discrete subgroup. -/
theorem original_projective_axial_pair_has_trivial_commutant {a b c : PSL2}
    (ha : IsAxial a) (hNon : ¬ Commute a b) (haC : Commute c a) (hbC : Commute c b) : c = 1 := by
  by_contra hOne
  let a' : AxialPSL := ⟨a, ha⟩
  obtain ⟨Q, hPos, hPeriod, hRead⟩ := exists_actualAxialPhysicalTranslation_frame a'
  have hc : physicalAxisTranslation Q (physicalLength a) =
      c * physicalAxisTranslation Q (physicalLength a) * c⁻¹ := by
    rw [← show a = physicalAxisTranslation Q (physicalLength a) from hPeriod, haC.eq]
    group
  obtain ⟨t, ht⟩ := signed_translation_of_axial_frame_commutant Q _ hPos c hc
  have ht₀ : t ≠ 0 := by
    rintro rfl
    exact hOne ((ht.trans (hRead 0).symm).trans (actualAxialPhysicalTranslation_zero a'))
  have hcAx : IsAxial c := by
    rw [ht]
    change IsAxial ((Q * diagonal t * Q⁻¹ : SL(2, ℝ)) : PSL2)
    apply (isAxial_mk_iff _).mpr
    rw [trace_conjugate, trace_diagonal, abs_of_pos (mul_pos (by norm_num) (Real.cosh_pos _))]
    have h := Real.one_lt_cosh.mpr (div_ne_zero ht₀ (by norm_num : (2 : ℝ) ≠ 0))
    linarith
  let c' : AxialPSL := ⟨c, hcAx⟩
  obtain ⟨U, hPos', hPeriod', hRead'⟩ := exists_actualAxialPhysicalTranslation_frame c'
  have hEach (f : PSL2) (hf : Commute c f) : ∃ t, f = actualAxialPhysicalTranslation c' t := by
    have he : physicalAxisTranslation U (physicalLength c) =
        f * physicalAxisTranslation U (physicalLength c) * f⁻¹ := by
      rw [← show c = physicalAxisTranslation U (physicalLength c) from hPeriod', hf.symm.eq]
      group
    obtain ⟨u, hu⟩ := signed_translation_of_axial_frame_commutant U _ hPos' f he
    exact ⟨u, hu.trans (hRead' u).symm⟩
  obtain ⟨s, hs⟩ := hEach a haC
  obtain ⟨u, hu⟩ := hEach b hbC
  apply hNon
  change a * b = b * a
  rw [hs, hu, ← actualAxialPhysicalTranslation_add, ← actualAxialPhysicalTranslation_add, add_comm]

private theorem conjugator_difference_is_physical
    {ρ σ : Representation R} (c : OriginalFineChamberConjugators E ρ σ)
    (i : I) {x y : V} (hx : (A i).deck • x = x) (hy : (A i).deck • y = y)
    (Q : SL(2, ℝ)) (hQ : NormalizesImageAxis ρ (A i).deck Q) :
    ∃ t : ℝ, (c.frame x)⁻¹ * c.frame y = physicalAxisTranslation Q t := by
  let a := (A i).deck
  have hxy : c.frame x * ρ.hom a * (c.frame x)⁻¹ =
      c.frame y * ρ.hom a * (c.frame y)⁻¹ :=
    (c.on_stabilizer x a hx).symm.trans (c.on_stabilizer y a hy)
  have he : ρ.hom a = (c.frame x)⁻¹ * c.frame y * ρ.hom a *
      ((c.frame x)⁻¹ * c.frame y)⁻¹ := by
    calc
      _ = (c.frame x)⁻¹ * (c.frame x * ρ.hom a * (c.frame x)⁻¹) * c.frame x := by group
      _ = _ := by rw [hxy]; group
  rw [hQ.2] at he
  exact signed_translation_of_axial_frame_commutant Q _ hQ.1 _ he

private theorem fine_cuff_collapse_of_different_wall (hA : IsSimpleCut Γ A)
    {i j : I} (hij : i ≠ j) {x y : V} (hXY : (T).Adj x y) (hJ : (C j) x ≠ (C j) y) :
    (C i) x = (C i) y := by
  obtain ⟨hNe, L, hx, hy⟩ := hXY
  obtain ⟨k, d, hL⟩ := L.property
  have hk : k = j := by
    by_contra h
    exact hJ ((original_singleton_cut_collapse_shared_wall Γ A j hA hNe L hx hy k d hL).1 h)
  subst k
  exact (original_singleton_cut_collapse_shared_wall Γ A i hA hNe L hx hy j d hL).1 hij.symm

/-- One genuine physical retwist makes the chamber frames agree across
its own wall orbit and keeps every previously matched wall matched. -/
theorem original_fine_match_one_cuff
    (l : SL2Lift (Deck Γ)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    {L : Fin n → ℝ} (ρ σ : BorderedWP.MarkedRepresentation P L)
    (c : OriginalFineChamberConjugators E ρ.val σ.val) (i : I)
    (hMove : ∀ t, ∃ τ : BorderedWP.MarkedRepresentation P L,
      BorderedWP.PhysicalTwistRelation E i ρ τ t) :
    ∃ (t : ℝ) (τ : BorderedWP.MarkedRepresentation P L)
      (c' : OriginalFineChamberConjugators E τ.val σ.val),
      BorderedWP.PhysicalTwistRelation E i ρ τ t ∧
      ∀ (j : I) (x y : V), (T).Adj x y → (C j) x ≠ (C j) y →
        (j = i ∨ c.frame x = c.frame y) → c'.frame x = c'.frame y := by
  classical
  have hA : IsSimpleCut Γ A := ⟨E.simple, E.disjoint⟩
  obtain ⟨x₀, y₀, hne, hx₀, hy₀, hLeft, hRight, hxFix, hyFix⟩ :=
    actual_fine_retained_wall_has_based_shores Γ A i (E.sides i) hA
  let a : AxialPSL := ⟨ρ.val.hom (A i).deck, marked_reference_axis_is_axial ρ l (A i)⟩
  obtain ⟨Q₀, hPos, hNorm, _⟩ := exists_actualAxialPhysicalTranslation_frame a
  have hQ₀ : NormalizesImageAxis ρ.val (A i).deck Q₀ := ⟨hPos, hNorm⟩
  obtain ⟨t, ht⟩ := conjugator_difference_is_physical E c i hxFix hyFix Q₀ hQ₀
  obtain ⟨τ, hτ⟩ := hMove t
  obtain ⟨Q, hRel⟩ := hτ
  have hQ : NormalizesImageAxis ρ.val (A i).deck Q := by
    rcases hRel with h | ⟨_, _, h⟩
    · exact h.2.1
    · exact h.1
  have hTime : physicalAxisTranslation Q t = physicalAxisTranslation Q₀ t :=
    actual_twist_translation_eq_of_normalizations Q Q₀ _ hQ.1 (hQ.2.symm.trans hQ₀.2) t
  obtain ⟨b, hb⟩ := original_fine_retwist_reads_raw_physical_twist A i (E.sides i) hA
    ρ.val τ.val Q t hQ hRel x₀
  let w := original_fine_retwist_weight A i (E.sides i) ρ.val Q t
  let hT := native_dualGraph_isTree Γ A hA
  let p := treePathProduct hT w x₀
  have hW := original_fine_retwist_weight_properties A i (E.sides i) hA ρ.val Q hQ t
  have hw (x y : V) (_ : (T).Adj x y) : w y x = (w x y)⁻¹ := hW.1 x y
  have hP (d : Deck Γ) (v : V) : p (d • v) = b * τ.val.hom d * b⁻¹ * p v * (ρ.val.hom d)⁻¹ := by
    have he := original_fine_retwist_deck_vertex_transport A i (E.sides i) hA ρ.val Q hQ t x₀ v d
    change original_fine_retwist_deck A i (E.sides i) hA ρ.val Q hQ t x₀ d * p v =
      p (d • v) * ρ.val.hom d at he
    rw [hb] at he
    exact (eq_mul_inv_iff_mul_eq).mpr he.symm
  let c' : OriginalFineChamberConjugators E τ.val σ.val :=
    { frame := fun v => c.frame v * (p v)⁻¹ * b
      on_stabilizer := by
        intro v d hd
        have he := hP d v
        rw [hd] at he
        have hMul := (eq_mul_inv_iff_mul_eq).mp he
        have he' : ρ.val.hom d = (p v)⁻¹ * b * τ.val.hom d * b⁻¹ * p v := by
          calc
            _ = (p v)⁻¹ * (p v * ρ.val.hom d) := by group
            _ = _ := by rw [hMul]; group
        rw [c.on_stabilizer v d hd]
        nth_rw 1 [he']
        group
      on_translate := by
        intro d v
        rw [c.on_translate, hP]
        group }
  have hBased : c'.frame x₀ = c'.frame y₀ := by
    have hXY : (T).Adj x₀ y₀ := ⟨hne, originalLiftedWall Γ A i 1, hx₀, hy₀⟩
    have hpy : p y₀ = p x₀ * ((c.frame x₀)⁻¹ * c.frame y₀) := by
      exact (treePathProduct_trans hT w hw x₀ x₀ y₀).trans
        (congrArg (fun z => p x₀ * z) <|
          (treePathProduct_adj hT w hw hXY).trans ((hW.2.2 x₀ y₀ hLeft hRight).trans
            (hTime.trans ht.symm)))
    change c.frame x₀ * (p x₀)⁻¹ * b = c.frame y₀ * (p y₀)⁻¹ * b
    rw [hpy]
    group
  refine ⟨t, τ, c', ⟨Q, hRel⟩, ?_⟩
  intro j x y hXY hJ hOld
  by_cases hji : j = i
  · subst j
    obtain ⟨d, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ :=
      actual_fine_retained_wall_incidence_orbit Γ A i hA hne hx₀ hy₀ hXY hJ
    · rw [c'.on_translate, c'.on_translate, hBased]
    · rw [c'.on_translate, c'.on_translate, hBased]
  · have hEq : c.frame x = c.frame y := hOld.resolve_left hji
    have hCollapse := fine_cuff_collapse_of_different_wall E hA (Ne.symm hji) hXY hJ
    have hWeight : w x y = 1 :=
      original_fine_retwist_weight_of_collapsed A i (E.sides i) hA ρ.val Q hQ t hCollapse
    have hp : p y = p x := by
      change treePathProduct hT w x₀ y = p x
      rw [treePathProduct_trans hT w hw x₀ x y, treePathProduct_adj hT w hw hXY, hWeight, mul_one]
    change c.frame x * (p x)⁻¹ * b = c.frame y * (p y)⁻¹ * b
    rw [hp, hEq]

end WP.V5.BoundaryRelabelProposal
