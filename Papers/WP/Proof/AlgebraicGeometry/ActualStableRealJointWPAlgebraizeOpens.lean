import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPAlgebraizeFibre

/-! Choose matching affine opens using only the finite excluded closed points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Comparison

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre

local notation "k₀" => Spec (CommRingCat.of ℂ)
local notation "o" => IsLocalRing.closedPoint ℂ
variable {g n : ℕ} {hr : 2 < 2 * g + n}
    {Y Z : Physical.Object g n} [Smooth Y.prestable.projection] [Smooth Z.prestable.projection]
    {f : Surface hr Y → Surface hr Z}
local notation "X" => Y.prestable.curve
local notation "T" => Z.prestable.curve
local notation "p" => Y.prestable.projection
local notation "q" => Z.prestable.projection
local notation "M" => Surface hr Y
local notation "N" => Surface hr Z

omit [Smooth Y.prestable.projection] in
theorem matched_opens (h : ∀ z, {x | f x = z}.Finite) (a : X) :
    ∃ (U : (X).Opens) (V : (T).Opens), IsAffineOpen U ∧ IsAffineOpen V ∧
      a ∈ U ∧ ∀ x, site x ∈ U → site (f x) ∈ V := by
  let _ := Deligne.Split.stable_noetherian Y
  let _ := Y.prestable.lfp
  obtain ⟨w,hw,hc⟩ := (isClosed_closure (s := ({a} : Set (X)))).exists_closed_singleton
    ⟨a,subset_closure (Set.mem_singleton a)⟩
  let y : Surface hr Y := ⟨pointOfClosedPoint (p) w hc,pointOfClosedPoint_comp _ _ _⟩
  have hy : site y = w := pointOfClosedPoint_apply _ _ _ _
  obtain ⟨V,hV,hv,_⟩ := exists_isAffineOpen_mem_and_subset (x := site (f y)) (U := ⊤) trivial
  let D := {x | site (f x) ∉ V}
  have hd : D.Finite := by
    have ht := (exceptional hr (U := V) ⟨_,hv⟩).biUnion (fun z _ => h z)
    exact ht.subset fun x hx => Set.mem_iUnion₂.mpr ⟨f x,hx,rfl⟩
  let W : (X).Opens :=
    ⟨(⋃ x ∈ D, {site x})ᶜ,(hd.isClosed_biUnion fun x _ => site_closed x).isOpen_compl⟩
  have hw' : w ∈ W := by
    intro h'
    obtain ⟨x,hx,he⟩ := Set.mem_iUnion₂.mp h'
    have hxy := site_injective (hy.trans (show w = site x from he))
    exact hx (hxy ▸ hv)
  have ha : a ∈ W := (specializes_iff_mem_closure.mpr hw).mem_open W.isOpen hw'
  obtain ⟨U,hU,hu,hl⟩ := exists_isAffineOpen_mem_and_subset ha
  refine ⟨U,V,hU,hV,hu,fun x hx => ?_⟩
  by_contra hn
  exact hl hx (Set.mem_iUnion₂.mpr ⟨x,hn,rfl⟩)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Comparison
