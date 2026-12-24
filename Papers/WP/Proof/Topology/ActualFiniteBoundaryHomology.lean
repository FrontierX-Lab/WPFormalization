import Papers.WP.Proof.Topology.ActualNativeCoverHomotopy
import Papers.WP.Proof.Topology.RationalCircleHomology
import Mathlib.Data.Fintype.Option

noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits Set
open WP.Topology WP.Topology.RationalHomology WP.Topology.RationalMayerVietoris

namespace WP.Topology.RationalFiniteCircles

abbrev circleSum (I : Type) := Σ _ : I, RationalCircle.circle

def sumHomologyIso (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (n : ℕ) :
    group X n ⊞ group Y n ≅ group (X ⊕ Y) n := by
  let U : Set (X ⊕ Y) := range Sum.inl
  let V : Set (X ⊕ Y) := range Sum.inr
  let eU : X ≃ₜ U := _root_.Topology.IsEmbedding.inl.toHomeomorph
  let eV : Y ≃ₜ V := _root_.Topology.IsEmbedding.inr.toHomeomorph
  have hU : IsOpen U := isOpen_range_inl
  have hV : IsOpen V := isOpen_range_inr
  have hc (p : X ⊕ Y) : p ∈ interior U ∨ p ∈ interior V := by
    cases p with
    | inl x => exact Or.inl (by rw [hU.interior_eq]; exact mem_range_self x)
    | inr y => exact Or.inr (by rw [hV.interior_eq]; exact mem_range_self y)
  have hd : Disjoint U V := by
    apply disjoint_left.mpr
    rintro p ⟨x, hx⟩ ⟨y, hy⟩
    cases hx.trans hy.symm
  exact biprod.mapIso (homotopyEquivIso eU.toHomotopyEquiv n)
    (homotopyEquivIso eV.toHomotopyEquiv n) ≪≫
      disjointHomologyIso (TopCat.of (X ⊕ Y)) U V hc hd n

def reindex {I J : Type} (e : I ≃ J) : circleSum I ≃ₜ circleSum J where
  toFun p := ⟨e p.1, p.2⟩
  invFun p := ⟨e.symm p.1, p.2⟩
  left_inv := by rintro ⟨i, x⟩; simp
  right_inv := by rintro ⟨i, x⟩; simp
  continuous_toFun := continuous_sigma fun i =>
    continuous_sigmaMk (σ := fun _ : J => RationalCircle.circle) (i := e i)
  continuous_invFun := by
    apply continuous_sigma
    intro i
    exact continuous_sigmaMk (σ := fun _ : I => RationalCircle.circle) (i := e.symm i)

def optionSum (I : Type) : circleSum (Option I) ≃ₜ RationalCircle.circle ⊕ circleSum I where
  toFun p := match p with
    | ⟨none, x⟩ => Sum.inl x
    | ⟨some i, x⟩ => Sum.inr ⟨i, x⟩
  invFun p := match p with
    | Sum.inl x => ⟨none, x⟩
    | Sum.inr ⟨i, x⟩ => ⟨some i, x⟩
  left_inv := by rintro ⟨_ | i, x⟩ <;> rfl
  right_inv := by rintro (x | ⟨i, x⟩) <;> rfl
  continuous_toFun := by
    apply continuous_sigma
    intro i
    cases i
    · exact continuous_inl
    · exact continuous_inr.comp continuous_sigmaMk
  continuous_invFun := by
    apply continuous_sum_dom.mpr
    constructor
    · exact continuous_sigmaMk (σ := fun _ : Option I => RationalCircle.circle) (i := none)
    · apply continuous_sigma
      intro i
      exact continuous_sigmaMk (σ := fun _ : Option I => RationalCircle.circle) (i := some i)

/-- A finite sum of genuine singular circles, including the empty sum. -/
theorem homology (I : Type) [Finite I] (n : ℕ) :
    Module.Finite ℚ (group (circleSum I) n) ∧
      Module.finrank ℚ (group (circleSum I) n) =
        (if n = 0 ∨ n = 1 then Nat.card I else 0) ∧
      (2 ≤ n → IsZero (group (circleSum I) n)) := by
  have h (J : Type) [Finite J] : ∀ m : ℕ,
      Module.Finite ℚ (group (circleSum J) m) ∧
        Module.finrank ℚ (group (circleSum J) m) =
          (if m = 0 ∨ m = 1 then Nat.card J else 0) ∧
        (2 ≤ m → IsZero (group (circleSum J) m)) := by
    apply Finite.induction_empty_option (P := fun J => ∀ m : ℕ,
      Module.Finite ℚ (group (circleSum J) m) ∧
        Module.finrank ℚ (group (circleSum J) m) =
          (if m = 0 ∨ m = 1 then Nat.card J else 0) ∧
        (2 ≤ m → IsZero (group (circleSum J) m)))
    · intro α β e ih m
      let eH := homotopyEquivIso (reindex e).toHomotopyEquiv m
      let := (ih m).1
      refine ⟨eH.toLinearEquiv.finiteDimensional, ?_, ?_⟩
      · rw [← eH.toLinearEquiv.finrank_eq, (ih m).2.1, Nat.card_congr e]
      · intro hm
        exact ((ih m).2.2 hm).of_iso eH.symm
    · intro m
      have hz := empty_homology_isZero (circleSum PEmpty) m
      let := ModuleCat.isZero_iff_subsingleton.mp hz
      refine ⟨inferInstance, ?_, fun _ => hz⟩
      simp [Module.finrank_zero_of_subsingleton]
    · intro α _ ih m
      let eH := sumHomologyIso RationalCircle.circle (circleSum α) m ≪≫
        homotopyEquivIso (optionSum α).symm.toHomotopyEquiv m
      let := RationalCircle.circle_finite m
      let := (ih m).1
      let eP := ModuleCat.biprodIsoProd (group RationalCircle.circle m) (group (circleSum α) m)
      let : Module.Finite ℚ
          ((group RationalCircle.circle m ⊞ group (circleSum α) m) : ModuleCat ℚ) :=
        eP.symm.toLinearEquiv.finiteDimensional
      refine ⟨eH.toLinearEquiv.finiteDimensional, ?_, ?_⟩
      · rw [← eH.toLinearEquiv.finrank_eq, eP.toLinearEquiv.finrank_eq, Module.finrank_prod,
          RationalCircle.circle_finrank, (ih m).2.1]
        by_cases hm : m = 0 ∨ m = 1 <;> simp [hm, Nat.card_eq_fintype_card, add_comm]
      · intro hm
        have hz : IsZero (group RationalCircle.circle m ⊞ group (circleSum α) m) :=
          (biprod_isZero_iff _ _).mpr
            ⟨RationalCircle.circle_higher_isZero m hm, (ih m).2.2 hm⟩
        exact hz.of_iso eH.symm
  exact h I n

/-- The exact original positive periods are normalized by genuine circle homeomorphisms. -/
def periodSum (I : Type) (period : I → ℝ) (hp : ∀ i, 0 < period i) :
    (Σ i, AddCircle (period i)) ≃ₜ circleSum I where
  toEquiv := Equiv.sigmaCongrRight fun i =>
    (AddCircle.homeomorphAddCircle (period i) 1 (ne_of_gt (hp i)) one_ne_zero).toEquiv
  continuous_toFun := continuous_sigma fun i => continuous_sigmaMk.comp
    (AddCircle.homeomorphAddCircle (period i) 1 (ne_of_gt (hp i)) one_ne_zero).continuous
  continuous_invFun := continuous_sigma fun i => continuous_sigmaMk.comp
    (AddCircle.homeomorphAddCircle (period i) 1 (ne_of_gt (hp i)) one_ne_zero).symm.continuous

theorem periodSum_forward (I : Type) (period : I → ℝ) (hp : ∀ i, 0 < period i)
    (p : Σ i, AddCircle (period i)) :
    periodSum I period hp p = ⟨p.1,
      AddCircle.homeomorphAddCircle (period p.1) 1 (ne_of_gt (hp p.1)) one_ne_zero p.2⟩ := rfl

end WP.Topology.RationalFiniteCircles

open scoped UpperHalfPlane MatrixGroups Topology
namespace WP.Geometry.HyperbolicModel.FiniteCut

open ConvexDomain PrimitiveAxisBridge
variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ))
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
variable (z : ℍ) (hz : z ∈ cutOpen Δ F)
local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "B" => boundary Γ C
local notation "J" => ConnectedComponents B

/-- Homology of the original entire physical boundary, through the whole accepted circle sum. -/
def finiteCutBoundaryHomologyIso (n : ℕ) :
    group (RationalFiniteCircles.circleSum J) n ≅ group B n :=
  homotopyEquivIso ((RationalFiniteCircles.periodSum J
    (finiteCutBoundaryPeriod Δ F hs hd z hz)
    (finiteCutBoundaryPeriod_pos Δ F hs hd z hz)).symm.trans
      (finiteCutBoundaryCircleSum Δ F hs hd z hz)).toHomotopyEquiv n

include hs hd hz in
theorem finiteCutBoundaryHomology_finite (n : ℕ) : Module.Finite ℚ (group B n) := by
  let := finite_cut_boundary_components Δ F hs hd z hz
  let := (RationalFiniteCircles.homology J n).1
  exact (finiteCutBoundaryHomologyIso Δ F hs hd z hz n).toLinearEquiv.finiteDimensional

include hs hd hz in
theorem finiteCutBoundaryHomology_finrank (n : ℕ) :
    Module.finrank ℚ (group B n) = if n = 0 ∨ n = 1 then Nat.card J else 0 := by
  let := finite_cut_boundary_components Δ F hs hd z hz
  rw [← (finiteCutBoundaryHomologyIso Δ F hs hd z hz n).toLinearEquiv.finrank_eq]
  exact (RationalFiniteCircles.homology J n).2.1

include hs hd hz in
theorem finiteCutBoundaryHomology_higher_isZero (n : ℕ) (hn : 2 ≤ n) :
    IsZero (group B n) := by
  let := finite_cut_boundary_components Δ F hs hd z hz
  exact ((RationalFiniteCircles.homology J n).2.2 hn).of_iso
    (finiteCutBoundaryHomologyIso Δ F hs hd z hz n).symm

include hs hd hz in
/-- The actual three-term singular Betti Euler is zero; no replacement Euler is defined. -/
theorem finiteCutBoundaryHomology_euler :
    (Module.finrank ℚ (group B 0) : ℤ) - Module.finrank ℚ (group B 1) +
      Module.finrank ℚ (group B 2) = 0 := by
  rw [finiteCutBoundaryHomology_finrank Δ F hs hd z hz,
    finiteCutBoundaryHomology_finrank Δ F hs hd z hz,
    finiteCutBoundaryHomology_finrank Δ F hs hd z hz]
  norm_num

end WP.Geometry.HyperbolicModel.FiniteCut
