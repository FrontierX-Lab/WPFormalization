import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneNormalLanding

/-! Both source charts can be sampled simultaneously at smooth curves. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained

open WP.Geometry.Prestable Retained.Valuation
open ComplexEtale ComplexEtale.Forget Pieces Clutch.Contract
open Filter
open scoped _root_.Topology
local notation:max "pt " R:max => Spec (CommRingCat.of R)

namespace Normal
variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}
    {P : Pieces Y d} {Q : Pieces Z e} {H : DropSystem g n}
open SmoothingDensity StableMarkedFamilyOver
variable (hZ : chartAtlas Z) {S : Q.Pairs} (a : Arrow S)

def overlapChart : LocalChart ((S a.i a.j).span.left ≫ (Q.family a.i).ground) e where
  projection := (S a.i a.j).span.left ≫ (Q a.i).coordinates.projection
  etale := by
    let _ := (S a.i a.j).left
    let _ := (Q a.i).coordinates.etale
    infer_instance
  base := by rw [Category.assoc,(Q a.i).coordinates.base]; rfl
  point := a.branch.point
  domain := (diagram S).overlap a
  isOpen := a.branch.change.open_source
  analytic := a.branch.regular
  section_eq z hz := by
    rw [← Category.assoc,a.branch.left z hz,(Q a.i).coordinates.section_eq z (a.branch.source hz)]

include hZ in
theorem overlap_eq {z : Model e} (hz : z ∈ (diagram S).overlap a)
    {f g : Model e → ℂ} (hf : ContinuousAt f z) (hg : ContinuousAt g z)
    (he : ∀ᶠ t in 𝓝 z,
       (Q a.i).coordinates.point t (IsLocalRing.closedPoint ℂ) ∈ good (Q.family a.i).family →
       (Q a.j).coordinates.point (a.branch.change t) (IsLocalRing.closedPoint ℂ) ∈
         good (Q.family a.j).family → f t = g t) : f z = g z := by
  let _ := (S a.i a.j).affine
  let _ := (S a.i a.j).left
  let _ := (S a.i a.j).right
  let C := (S a.i a.j).span
  let L := C.left ⁻¹ᵁ (good (Q.family a.i).family)
  let M := C.right ⁻¹ᵁ (good (Q.family a.j).family)
  have hl : Dense (L : Set (S a.i a.j).W) :=
    (smooth_dense hZ Q a.i).preimage C.left.isOpenMap
  have hr : Dense (M : Set (S a.i a.j).W) :=
    (smooth_dense hZ Q a.j).preimage C.right.isOpenMap
  apply (sample (overlapChart a) (L ⊓ M) (hl.inter_of_isOpen_left hr L.isOpen)).eq hz hf hg
  filter_upwards [he,a.branch.change.open_source.mem_nhds hz] with t ht ht' hu
  apply ht
  · rw [← a.branch.left _ ht']
    exact hu.1
  rw [← a.branch.right _ ht']
  exact hu.2

end Normal

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
