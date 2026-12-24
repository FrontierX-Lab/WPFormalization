import Papers.WP.Proof.Local.TightFillingCover
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkedTransportedAxes
import Papers.WP.Proof.Geometry.HyperbolicDisjointAxisClasses
import Papers.WP.Proof.Geometry.CoherentSL.Lift

/-! Straightening distinct disjoint simple curves after filling the free cusps. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut.TightFill
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BasedCarrier WP.V5.Stage1 WP.V5.Stage1.CoherentLift WP.V5.Local.CutTree
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.FreeLoops
open Axial Axial.Classification

variable {Λ Δ : SurfaceGroup} (M : Cover Λ Δ)
local notation "π₀" => WP.V5.Local.Representation.projection Λ
local notation "π₁" => WP.V5.Local.Representation.projection Δ
local notation "pr" => WP.Geometry.HyperbolicModel.OrbitSurface.projection

theorem pull_projected (l : SL2Lift (Deck Δ)) (x y : ℍ)
    (h : pr l.group (M.develop x) = pr l.group (M.develop y)) :
    π₀ x = π₀ y := by
  obtain ⟨g,hg⟩ := (WP.Geometry.HyperbolicModel.OrbitSurface.projection_eq_iff l.group _ _).mp h
  obtain ⟨d,hd⟩ := M.onto (l.equivalence g)
  have he : M.develop ((d : PSL2) • x) = M.develop y := by
    rw [M.equivariant, hd, lift_action]
    exact hg
  obtain ⟨k,_,hk⟩ := M.fibre _ _ he
  exact (projection_eq_iff Λ _ _).mpr ⟨k*d,by rw [mul_smul]; exact hk⟩

abbrev arc (a : PSLAxis Λ) : C(unitInterval, ℍ) := ⟨fun t =>
  M.develop (a.axis (t.val * a.period)), M.develop.continuous.comp
    (a.isometry.continuous.comp (continuous_subtype_val.mul continuous_const))⟩

theorem lifted_image (l : SL2Lift (Deck Δ)) (a : PSLAxis Λ) (A : PSLAxis Δ)
    (ha : InjOn (π₀ ∘ a.axis) (Ico 0 a.period)) (hA : M.deck a.deck = A.deck) :
    ∃ (d : l.group) (ht : 2 < |Matrix.trace (d : SL(2, ℝ)).val|)
      (he : arc M a 1 = (d : SL(2, ℝ)) • arc M a 0),
      l.equivalence d = A.deck ∧ range A.axis = range (hyperbolicAxis d ht) ∧
        (SubgroupLoops.projectedLoop l.group (arc M a) d he).Simple := by
  let d := l.equivalence.symm A.deck
  have hd : l.equivalence d = A.deck := l.equivalence.apply_symm_apply _
  have hm : (QuotientGroup.mk (d : SL(2, ℝ)) : PSL2) = (A.deck : PSL2) :=
    (l.projects d).trans (congrArg Subtype.val hd)
  have hh : IsAxial (A.deck : PSL2) := ⟨A.axis,A.isometry,A.period,A.period_pos,A.translates⟩
  have ht := (isAxial_mk_iff _).mp (hm.symm ▸ hh)
  have he : arc M a 1 = (d : SL(2, ℝ)) • arc M a 0 := by
    rw [← lift_action, hd, ← hA]
    change M.develop (a.axis (1 * a.period)) =
      (M.deck a.deck : PSL2) • M.develop (a.axis (0 * a.period))
    rw [← M.equivariant, a.translates, zero_mul, zero_add, one_mul]
  refine ⟨d,ht,he,hd,?_,?_⟩
  · let B : PSLAxis Δ := ⟨A.deck,hyperbolicAxis d ht,isometry_hyperbolicAxis d ht,
      translationLength d,translationLength_pos d ht,fun t => by
        rw [← hm]
        exact hyperbolicAxis_translates d ht t,A.primitive⟩
    exact pslAxis_range_eq_of_deck_eq A B rfl
  intro s hs t hT hst
  have mem {u : unitInterval} (hu : u ∈ Ico 0 1) :
      u.val * a.period ∈ Ico 0 a.period :=
    ⟨mul_nonneg u.property.1 a.period_pos.le, mul_lt_of_lt_one_left a.period_pos hu.2⟩
  have h' := ha (mem hs) (mem hT) (pull_projected M l _ _ hst)
  exact Subtype.ext (mul_right_cancel₀ a.period_pos.ne' h')

set_option maxHeartbeats 1400000 in
-- Both pairs of deck transformations must be read in the same coherent lift.
theorem apart (a b : PSLAxis Λ) (A B : PSLAxis Δ)
    (ha : InjOn (π₀ ∘ a.axis) (Ico 0 a.period))
    (hb : InjOn (π₀ ∘ b.axis) (Ico 0 b.period))
    (hA : M.deck a.deck = A.deck) (hB : M.deck b.deck = B.deck)
    (hne : ¬ pslConjugateOrInverse A.deck B.deck)
    (hd : Disjoint (pslAxisTrace Λ a) (pslAxisTrace Λ b)) :
    Disjoint (pslAxisTrace Δ A) (pslAxisTrace Δ B) := by
  let l := classicalLift (Deck Δ) Δ.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck Δ) Δ.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck Δ) Δ.property.2
  obtain ⟨d,ht,he,hd',h₁,hf⟩ := lifted_image M l a A ha hA
  obtain ⟨e,hu,hv,he',h₂,hg⟩ := lifted_image M l b B hb hB
  let f := SubgroupLoops.projectedLoop l.group (arc M a) d he
  let g := SubgroupLoops.projectedLoop l.group (arc M b) e hv
  have hfg : Disjoint f.trace g.trace := by
    rw [Set.disjoint_left]
    rintro _ ⟨s,rfl⟩ ⟨t,h⟩
    have hx := pull_projected M l (a.axis (s.val*a.period)) (b.axis (t.val*b.period)) h.symm
    exact Set.disjoint_left.mp hd ⟨_, mem_range_self _,rfl⟩ ⟨_, mem_range_self _,hx.symm⟩
  rw [pslAxisTrace,pslAxisTrace,h₁,h₂,Set.disjoint_left]
  rintro _ ⟨_,⟨s,rfl⟩,rfl⟩ ⟨_,⟨t,rfl⟩,h⟩
  obtain ⟨x,hx⟩ := (projection_eq_iff Δ _ _).mp h
  let y := l.equivalence.symm x
  have hy : hyperbolicAxis d ht s = (y : SL(2, ℝ)) • hyperbolicAxis e hu t := by
    rw [← lift_action, show l.equivalence y = x from l.equivalence.apply_symm_apply _]
    exact hx.symm
  obtain ⟨c,h|h⟩ := conjugateOrInverse_of_disjoint_straight_axes_meet l.group
    f g hf hg _ _ (fun _ => rfl) (fun _ => rfl) d e he hv ht hu hfg y s t hy
  · apply hne
    refine ⟨l.equivalence c, Or.inl ?_⟩
    rw [← hd', ← he', h, map_mul, map_mul, map_inv]
  apply hne
  refine ⟨l.equivalence c, Or.inr ?_⟩
  rw [← hd', ← he', h, map_mul, map_mul, map_inv, map_inv]

end WP.V5.GenuineChildCut.TightFill
