import Papers.WP.Proof.Geometry.ActualFiniteCutFinitePhysicalSupports
import Papers.WP.Proof.Geometry.KleinRelativeSupportingHalfplanes
import Papers.WP.Proof.Geometry.ActualDirichletContacts

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicGaussBonnet

/-- The original comparison affine form is strictly negative at the original site
whenever the other actual site differs; no arbitrary normal-vector orientation is selected. -/
lemma kleinComparisonAffine_center_strict (o q : ℍ) (hne : o ≠ q) :
    kleinComparisonAffine o q (klein o) < 0 := by
  have hle : kleinDistanceForm o q (klein o) ≤ 0 :=
    (dist_le_iff_klein_halfplane o q o).mp (by
      simpa only [dist_self] using dist_nonneg (x := o) (y := q))
  have hn : kleinDistanceForm o q (klein o) ≠ 0 := by
    intro hh
    have hd := (dist_eq_iff_kleinDistanceForm_zero o q o).mpr hh
    exact hne (dist_eq_zero.mp (by simpa only [dist_self] using hd.symm))
  exact lt_of_le_of_ne hle hn

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)
variable (hf : OrbitSurface.area Δ univ ≠ ⊤)
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))

local notation "Γ" => pieceGroup Δ F z
local notation "o" => finiteCutInteriorCoreCenter Δ F z hz hf
local notation "T" => relativePhysicalSupportLines Δ F z hz hf hs hd
local notation "D" => relativeFiniteCutDomain Δ F z hz hf

/-- Genuine original seam/physical supports cover the ENTIRE real frontier and reconstruct
this same actual domain in the OPEN Klein disk. No ideal circle is added to its frontier. -/
theorem exists_relative_finite_supporting_halfplanes :
    ∃ G : Finset Γ, 1 ∉ G ∧
      ∃ ℓ : (G ⊕ T) → ℂ →ᴬ[ℝ] ℝ,
        (∀ a : G, ℓ (.inl a) = kleinComparisonAffine o (a.val • o)) ∧
        (∀ i : T, ∃ c ∈ F, ∃ δ : Δ, i.val = axisLift Δ c δ ∧
          ℓ (.inr i) = centerOrientedAffine (boundaryAxisAffine (liftFrame Δ c δ)) (klein z)) ∧
        (∀ i, ∀ x ∈ D, ℓ i (klein x) ≤ 0) ∧
        (∀ i, ℓ i (klein o) < 0) ∧
        (∀ x ∈ frontier D, ∃ i, ℓ i (klein x) = 0) ∧
        klein '' D = ball (0 : ℂ) 1 ∩
          ⋂ i ∈ (Finset.univ : Finset (G ⊕ T)), {w | ℓ i w ≤ 0} ∧
        ∀ x : ℍ, x ∈ D ↔ ∀ i, ℓ i (klein x) ≤ 0 := by
  classical
  obtain ⟨G, hG, hactive⟩ := exists_relative_finite_active_decks Δ F z hz hf hs hd
  obtain ⟨p, hpdata, hpsupport, hpstrict, hpzero⟩ :=
    exists_relative_physical_support_affines Δ F z hz hf hs hd
  let ℓ : (G ⊕ T) → ℂ →ᴬ[ℝ] ℝ := Sum.elim
    (fun a : G => kleinComparisonAffine o (a.val • o)) p
  have hsupport : ∀ i, ∀ x ∈ D, ℓ i (klein x) ≤ 0 := by
    intro i x hx
    cases i with
    | inl a => exact (dist_le_iff_klein_halfplane o (a.val • o) x).mp (hx.1 a.val)
    | inr i => exact hpsupport i x hx.2
  have hstrict : ∀ i, ℓ i (klein o) < 0 := by
    intro i
    cases i with
    | inl a =>
      apply kleinComparisonAffine_center_strict
      intro he
      have hfix : a.val = 1 := IsCancelSMul.eq_one_of_smul he.symm
      exact hG (hfix ▸ a.property)
    | inr i => exact hpstrict i
  have hclosed : IsClosed D :=
    fundamentalDomain_closed Γ (pieceDomain Δ F z) o (pieceDomain_closed Δ F z)
  have hoD : o ∈ D := ⟨center_mem_dirichletCell Γ o,
    subset_closure (finiteCutInteriorCoreCenter_mem_component Δ F z hz hf)⟩
  have hfront : ∀ x ∈ frontier D, ∃ i, ℓ i (klein x) = 0 := by
    intro x hxF
    have hxD := hclosed.frontier_subset hxF
    by_cases hxC : x ∈ frontier (pieceDomain Δ F z)
    · obtain ⟨L, hL, hxL⟩ := relative_physical_frontier_finite_lines Δ F z hz hf hs hd x hxD hxC
      exact ⟨.inr ⟨L, hL⟩, (hpzero ⟨L, hL⟩ x).mpr hxL⟩
    · have hxI : x ∈ interior (pieceDomain Δ F z) := by
        by_contra hn
        exact hxC ⟨subset_closure hxD.2, hn⟩
      have hxNotInterior : x ∉ interior (dirichletCell Γ o) := by
        intro hi
        apply hxF.2
        change x ∈ interior (dirichletCell Γ o ∩ pieceDomain Δ F z)
        rw [interior_inter]
        exact ⟨hi, hxI⟩
      have hxFrontCell : x ∈ frontier (dirichletCell Γ o) := ⟨subset_closure hxD.1, hxNotInterior⟩
      obtain ⟨a, ha⟩ := mem_iUnion.mp ((frontier_dirichletCell_eq Γ o).subset hxFrontCell).2
      have haG := hactive x hxD a.val a.property ha
      exact ⟨.inl ⟨a.val, haG⟩, (dist_eq_iff_kleinDistanceForm_zero o (a.val • o) x).mp ha⟩
  have heq := klein_image_eq_finite_supporting_halfplanes D o
    (Finset.univ : Finset (G ⊕ T)) ℓ hclosed hoD
    (fun i _ => hsupport i) (fun i _ => hstrict i)
    (fun x hx => by obtain ⟨i, hi⟩ := hfront x hx; exact ⟨i, Finset.mem_univ i, hi⟩)
  refine ⟨G, hG, ℓ, (fun _ => rfl), hpdata, hsupport, hstrict, hfront, heq, ?_⟩
  intro x
  constructor
  · intro hx i
    exact hsupport i x hx
  · intro hx
    exact (mem_iff_finite_klein_supporting_halfplanes D o (Finset.univ : Finset (G ⊕ T))
      ℓ hclosed hoD (fun i _ => hsupport i) (fun i _ => hstrict i)
      (fun y hy => by obtain ⟨i, hi⟩ := hfront y hy; exact ⟨i, Finset.mem_univ i, hi⟩) x).mpr
      (fun i _ => hx i)

end WP.Geometry.HyperbolicModel.FiniteCut
