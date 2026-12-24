import Papers.WP.Proof.AlgebraicGeometry.ActualClutchAffineNode
import Papers.WP.Proof.AlgebraicGeometry.ActualClutchOpenUnion
import Papers.WP.Proof.AlgebraicGeometry.ActualClutchSmoothBranch

/-! Gluing two smooth sections of nodal curves creates an ordinary split node. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch

variable {K : Type} [Field K] {X Y Z : Scheme.{0}}
local notation "k" => Spec (CommRingCat.of K)
local notation "o" => IsLocalRing.closedPoint K

theorem node_open {V : Scheme.{0}} (r : Z ⟶ k) (u : V ⟶ Z) [IsOpenImmersion u]
    (z : V) (h : Nonempty (NodeNeighbourhood (u ≫ r) z)) :
    Nonempty (NodeNeighbourhood r (u z)) := by
  obtain ⟨c⟩ := h
  let : Etale c.toCurve := c.curveEtale
  let : Etale c.toNode := c.nodeEtale
  exact ⟨{
    U := c.U
    toCurve := c.toCurve ≫ u
    toNode := c.toNode
    point := c.point
    curve_point := by rw [Scheme.Hom.comp_apply, c.curve_point]
    origin_point := c.origin_point
    ground_square := by simpa only [Category.assoc] using c.ground_square
  }⟩

set_option maxHeartbeats 1300000 in
-- Work on one affine open whose two closed traces are smooth curves.
theorem at_intersection [IsReduced Z] (p : X ⟶ k) (q : Y ⟶ k) (r : Z ⟶ k)
    (a : k ⟶ X) (b : k ⟶ Y) (ha : a ≫ p = 𝟙 _) (hb : b ≫ q = 𝟙 _)
    (sa : SmoothSectionNeighbourhood p a) (sb : SmoothSectionNeighbourhood q b)
    (i : X ⟶ Z) (j : Y ⟶ Z) [IsClosedImmersion i] [IsClosedImmersion j]
    (hi : i ≫ r = p) (hj : j ≫ r = q) (h : IsPullback a b i j)
    (hc : Set.range i ∪ Set.range j = Set.univ) (hp : AtWorstNodal p) (hq : AtWorstNodal q) :
    Nonempty (NodeNeighbourhood r ((a ≫ i) o)) := by
  obtain ⟨U, hu, hU⟩ := smooth_branch p a hp sa i
  obtain ⟨V, hv, hV⟩ := smooth_branch q b hq sb j
  rw [← h.w] at hv
  obtain ⟨W, hw, hz, hW⟩ := exists_isAffineOpen_mem_and_subset
    (show (a ≫ i) o ∈ U ⊓ V from ⟨hu, hv⟩)
  let u := W.ι
  let s := pullback.fst i u
  let t := pullback.fst j u
  let m := pullback.snd i u
  let n := pullback.snd j u
  have : IsAffine W.toScheme := hw
  have : IsAffine (pullback i u) := isAffine_of_isAffineHom m
  have : IsAffine (pullback j u) := isAffine_of_isAffineHom n
  have : SmoothOfRelativeDimension 1 (s ≫ p) := hU W (fun _ h' => (hW h').1)
  have : SmoothOfRelativeDimension 1 (t ≫ q) := hV W (fun _ h' => (hW h').2)
  have hs : Set.range (a ≫ i) ⊆ Set.range u := by
    rintro _ ⟨x, rfl⟩
    rw [Subsingleton.elim x (o)]
    exact ⟨⟨_, hz⟩, rfl⟩
  let c := IsOpenImmersion.lift u (a ≫ i) hs
  have h₀ : c ≫ u = a ≫ i := IsOpenImmersion.lift_fac _ _ _
  let a' := pullback.lift a c h₀.symm
  let b' := pullback.lift b c (h.w.symm.trans h₀.symm)
  have h₁ : a' ≫ s = a := pullback.lift_fst _ _ _
  have h₂ : b' ≫ t = b := pullback.lift_fst _ _ _
  have he : a' ≫ m = c := pullback.lift_snd _ _ _
  have hm : m ≫ u ≫ r = s ≫ p := by
    rw [← Category.assoc, ← show s ≫ i = m ≫ u from pullback.condition, Category.assoc, hi]
  have hn : n ≫ u ≫ r = t ≫ q := by
    rw [← Category.assoc, ← show t ≫ j = n ≫ u from pullback.condition, Category.assoc, hj]
  have hnode := affine_union (s ≫ p) (t ≫ q) (u ≫ r) a' b'
    (by rw [← Category.assoc, h₁, ha]) (by rw [← Category.assoc, h₂, hb]) m n hm hn
    (trace_pushout h hc u h₁ h₂)
  rw [he] at hnode
  rw [← h₀]
  exact node_open r u _ hnode

end WP.AlgebraicGeometry.MarkedCurves.Clutch
