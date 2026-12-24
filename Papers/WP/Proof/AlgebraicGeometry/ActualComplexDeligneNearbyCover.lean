import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneNearbyRead

/-! Restrict both fields to a genuine plane partition on each sufficiently close fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

open WP.AlgebraicGeometry.MarkedCurves.Deligne
open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

local notation "ground" => Spec (CommRingCat.of ℂ)

namespace FibreIntegral.Relative.Nearby

variable {d : ℕ} {x y : Model d} {ι : Type} [Fintype ι]
    {C : Cover ι (Hermitian.J d) x} (f g : Field C) (i j : ι)
local notation "F" i:max j:max => Change.F (C.change i j)

theorem unity_near (C : Cover ι (Hermitian.J d) x) (i : ι) :
    ∀ᶠ y in 𝓝 x, ∀ z ∈ tsupport (restrict y (C.weight i i)),
      (∑ j, restrict y (C.weight i j)) =ᶠ[𝓝 z] 1 := by
  have he : ∀ z, (x, z) ∈ tsupport (C.weight i i) →
      ∀ᶠ p in 𝓝 (x, z), (∑ j, C.weight i j) =ᶠ[𝓝 p] 1 :=
    fun z hz => (C.unity i z hz).eventuallyEq_nhds
  filter_upwards [on_support (C.compact i) he] with y hy z hz
  filter_upwards [(hy z hz).comp_tendsto ((continuous_const.prodMk continuous_id).tendsto z)]
    with w hw
  simp only [Finset.sum_apply,Function.comp_apply,restrict] at hw ⊢
  exact hw

def FitsPlane (y : Model d) (K : Plane.Cover ι) : Prop :=
  (∀ i j, K.weight i j = restrict y (C.weight i j)) ∧
    ∃ s t : Plane.Field K, (∀ i, s.val i = restrict y (f.val i)) ∧
      ∀ i, t.val i = restrict y (g.val i)

theorem plane_near (h : Reversible C) :
    ∀ᶠ y in 𝓝 x, ∃ K : Plane.Cover ι, FitsPlane f g y K := by
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr
    (fun j => left_near f g i j h)),eventually_all.mpr (unity_near C)] with y hy hu
  have hr (i j z) (hz : z ∈ (changes f g i j y).source) :
      C.weight i j (y, z) = C.weight j j (y, changes f g i j y z) ∧
      C.weight i i (y, z) = C.weight j i (y, changes f g i j y z) ∧
      f.val i (y, z) = f.val j (y, changes f g i j y z) ∧
      g.val i (y, z) = g.val j (y, changes f g i j y z) := by
    have hv : valid (F i j) (F j i) (reads f g i j) (y, z) := hz.1
    rw [show (y, changes f g i j y z) = _ from to_slice _ _ _ _ hv]
    exact hv.self_of_nhds.2.2.2
  let K : Plane.Cover ι := {
    weight := fun i j => restrict y (C.weight i j)
    smooth := fun i j => (C.smooth i j).comp (contDiff_const.prodMk contDiff_id)
    compact := fun i => restrict_compact y (C.compact i)
    unity := hu
    change := fun i j => changes f g i j y
    holomorphic := fun i j z hz =>
      (analytic (F i j) (F j i) (reads f g i j) y hz.1).differentiableAt
    left := fun i j z hz => hy i j z hz.1 hz.2
    right := fun i j z hz => hy j i z hz.1 hz.2
    move := fun i j z hz => ⟨(hr i j z hz).1,(hr i j z hz).2.1⟩ }
  exact ⟨K,fun _ _ => rfl,⟨fun i => restrict y (f.val i),
    fun i => (f.smooth i).comp (contDiff_const.prodMk contDiff_id),
    fun i j z hz => (hr i j z hz).2.2.1⟩,⟨fun i => restrict y (g.val i),
    fun i => (g.smooth i).comp (contDiff_const.prodMk contDiff_id),
    fun i j z hz => (hr i j z hz).2.2.2⟩,fun _ => rfl,fun _ => rfl⟩

end FibreIntegral.Relative.Nearby

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
