import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleFieldPointOpen
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.Topology.KrullDimension
import Mathlib.Topology.DiscreteSubset

/-! Krull dimension detected on actual specialization chains and étale charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry

attribute [local instance] specializationOrder

/-- A sober scheme has Krull dimension at most one exactly when it has no
two strict successive specializations of actual points. -/
theorem actualScheme_dimensionLeOne_iff_specializations (X : Scheme.{0}) :
    topologicalKrullDim X ≤ 1 ↔
      ∀ x y z : X, y ⤳ x → z ⤳ y → x = y ∨ y = z := by
  rw [topologicalKrullDim, Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X)),
    Order.krullDim_le_one_iff]
  constructor
  · intro h x y z hyx hzy
    by_contra! hne
    have hxy : x < y := lt_of_le_of_ne hyx hne.1
    have hyz : y < z := lt_of_le_of_ne hzy hne.2
    exact (h y).elim (not_isMin_iff.mpr ⟨x, hxy⟩) (not_isMax_iff.mpr ⟨z, hyz⟩)
  · intro h y
    by_contra! hne
    obtain ⟨x, hxy⟩ := not_isMin_iff.mp hne.1
    obtain ⟨z, hyz⟩ := not_isMax_iff.mp hne.2
    exact (h x y z hxy.le hyz.le).elim hxy.ne hyz.ne

/-- The original scheme has dimension at most one when it is covered
pointwise by actual generalizing charts of dimension at most one. -/
theorem actualScheme_dimensionLeOne_of_pointwiseGeneralizing
    {X : Scheme.{0}}
    (h : ∀ x : X, ∃ (Q : Scheme.{0}) (j : Q ⟶ X) (z : Q),
      j z = x ∧ GeneralizingMap j ∧ topologicalKrullDim Q ≤ 1) :
    topologicalKrullDim X ≤ 1 := by
  apply (actualScheme_dimensionLeOne_iff_specializations X).mpr
  intro x y z hyx hzy
  obtain ⟨Q, j, x', hx', hGen, hDim⟩ := h x
  obtain ⟨y', hyx', hy'⟩ := hGen (hx'.symm ▸ hyx)
  obtain ⟨z', hzy', hz'⟩ := hGen (hy'.symm ▸ hzy)
  rcases (actualScheme_dimensionLeOne_iff_specializations Q).mp hDim x' y' z' hyx' hzy' with hxy | hyz
  · exact Or.inl (hx'.symm.trans ((congrArg j hxy).trans hy'))
  · exact Or.inr (hy'.symm.trans ((congrArg j hyz).trans hz'))

/-- An actual étale scheme over a field has discrete underlying space. -/
theorem actualEtaleOverField_discrete {K : Type} [Field K] {X : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of K)) [Etale f] :
    DiscreteTopology X := by
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro x
  obtain ⟨L, _, i, hi, z, hz, _⟩ := actualEtaleFieldScheme_fieldOpenAt f x
  let : IsOpenImmersion i := hi
  have hi' : Set.range i = {x} := by
    ext y
    constructor
    · rintro ⟨p, rfl⟩
      exact (congrArg i (Subsingleton.elim p z)).trans hz
    · rintro rfl
      exact ⟨z, hz⟩
  rw [← hi']
  exact (i.opensRange).isOpen

/-- An actual étale morphism cannot contract a strict specialization,
since each actual point fibre is discrete. -/
theorem actualEtale_dimension_le {X Y : Scheme.{0}} (j : X ⟶ Y) [Etale j] :
    topologicalKrullDim X ≤ topologicalKrullDim Y := by
  rw [topologicalKrullDim, topologicalKrullDim,
    Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X)),
    Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := Y))]
  apply Order.krullDim_le_of_strictMono j
  intro x y hxy
  have hsp : y ⤳ x := hxy.le
  refine lt_of_le_of_ne (hsp.map j.continuous) fun hEq => ?_
  let p := j.fiberToSpecResidueField (j x)
  let : Etale p := MorphismProperty.pullback_snd j (Y.fromSpecResidueField (j x)) inferInstance
  let : DiscreteTopology (j.fiber (j x)) := actualEtaleOverField_discrete p
  have hDis : _root_.IsDiscrete (j ⁻¹' ({j x} : Set Y)) := by
    rw [← Scheme.Hom.range_fiberι]
    simpa only [Set.image_univ] using
      (isDiscrete_univ_iff.mpr inferInstance).image (j.fiberι (j x)).isEmbedding.toIsInducing
  exact hxy.ne (hDis.eq_of_specializes hsp hEq.symm rfl).symm

/-- A specializing surjection lifts two strict successive specializations
from the original base into the actual proper source. -/
theorem actualScheme_dimensionLeOne_of_specializingSurj {X Y : Scheme.{0}} (j : X ⟶ Y)
    (hSurj : Function.Surjective j) (hSpec : SpecializingMap j)
    (hDim : topologicalKrullDim X ≤ 1) : topologicalKrullDim Y ≤ 1 := by
  apply (actualScheme_dimensionLeOne_iff_specializations Y).mpr
  intro x y z hyx hzy
  obtain ⟨z', hz'⟩ := hSurj z
  obtain ⟨y', hzy', hy'⟩ := hSpec (hz'.symm ▸ hzy)
  obtain ⟨x', hyx', hx'⟩ := hSpec (hy'.symm ▸ hyx)
  rcases (actualScheme_dimensionLeOne_iff_specializations X).mp hDim x' y' z' hyx' hzy' with hxy | hyz
  · exact Or.inl (hx'.symm.trans ((congrArg j hxy).trans hy'))
  · exact Or.inr (hy'.symm.trans ((congrArg j hyz).trans hz'))

/-- A specializing surjection onto an actual one-dimensional base has
dimension at least one. -/
theorem actualScheme_oneLeDimension_of_specializingSurj {X Y : Scheme.{0}} (j : X ⟶ Y)
    (hSurj : Function.Surjective j) (hSpec : SpecializingMap j)
    (hDim : 1 ≤ topologicalKrullDim Y) : 1 ≤ topologicalKrullDim X := by
  by_contra! h
  have hNo : topologicalKrullDim X ≤ 0 := Order.le_of_lt_succ h
  rw [topologicalKrullDim, Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X)),
    Order.krullDim_nonpos_iff_forall_isMax] at hNo
  have hTooSmall : topologicalKrullDim Y ≤ 0 := by
    rw [topologicalKrullDim, Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := Y)),
      Order.krullDim_nonpos_iff_forall_isMax]
    intro y z hzy
    obtain ⟨z', hz'⟩ := hSurj z
    obtain ⟨y', hzy', hy'⟩ := hSpec (hz'.symm ▸ (show z ⤳ y from hzy))
    have he : z' = y' := le_antisymm ((hNo y') hzy') hzy'
    exact Eq.le (hz'.symm.trans ((congrArg j he).trans hy'))
  exact (by decide : ¬ ((1 : WithBot ℕ∞) ≤ 0)) (hDim.trans hTooSmall)

end WP.AlgebraicGeometry
