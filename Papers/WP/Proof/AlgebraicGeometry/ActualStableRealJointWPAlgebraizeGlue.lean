import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPAlgebraizeAgree

/-! Glue lifts over matched affine opens, retaining their values at all complex points. -/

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
local notation "X₀" => Y.prestable.curve
local notation "T" => Z.prestable.curve
local notation "p" => Y.prestable.projection
local notation "q" => Z.prestable.projection
local notation "M" => Surface hr Y
local notation "N" => Surface hr Z

omit [Smooth Z.prestable.projection] in
theorem glue_lifts (U : (X₀) → (X₀).Opens) (hU : ∀ w, w ∈ U w)
    (a : ∀ i, (U i).toScheme ⟶ (T)) (h : ∀ i, Represents f (U i).ι (a i)) :
    ∃ b : (X₀) ⟶ (T), b ≫ (q) = (p) ∧ ∀ x, x.point ≫ b = (f x).point := by
  let L : (X₀).OpenCover :=
    { I₀ := (X₀), X := fun i => U i, f := fun i => (U i).ι
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        refine ⟨fun w => ⟨w,?_⟩,inferInstance⟩
        exact ⟨⟨w,hU w⟩,rfl⟩ }
  have hag (i j : X₀) : pullback.fst (U i).ι (U j).ι ≫ a i =
      pullback.snd (U i).ι (U j).ι ≫ a j := by
    have h₁ := restrict_represents (h i) (pullback.fst (U i).ι (U j).ι)
    have h₂ := restrict_represents (h j) (pullback.snd (U i).ι (U j).ι)
    rw [pullback.condition] at h₁
    exact represents_unique h₁ h₂
  let b := L.glueMorphisms a hag
  have he (i : X₀) : (U i).ι ≫ b = a i := L.ι_glueMorphisms a hag i
  refine ⟨b,L.hom_ext _ _ (fun i => ?_),fun x => ?_⟩
  · change (U i).ι ≫ b ≫ (q) = (U i).ι ≫ (p)
    rw [← Category.assoc,he]
    exact (h i).1
  let i := site x
  have ht : Set.range x.point ⊆ Set.range (U i).ι := by
    rw [(U i).range_ι]
    rintro _ ⟨w,rfl⟩
    exact in_open.mp (hU i) (show w ∈ (⊤ : (k₀).Opens) from trivial)
  let v := IsOpenImmersion.lift (U i).ι x.point ht
  have hv : v ≫ (U i).ι = x.point := IsOpenImmersion.lift_fac _ _ _
  rw [← hv,Category.assoc,he]
  exact (h i).2 x v hv

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Comparison
