import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneNearbyCover

/-! Restrict any finite family of relative fields to one common plane cover. -/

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
    {C : Cover ι (Hermitian.J d) x} {τ : Type} (f : τ → Field C) (i j : ι)
local notation "F" i:max j:max => Change.F (C.change i j)

def readsAll (p : Model d × ℂ) : Prop :=
  C.weight i j p = C.weight j j ((F i j) p) ∧
  C.weight i i p = C.weight j i ((F i j) p) ∧
  ∀ t, (f t).val i p = (f t).val j ((F i j) p)

def changesAll (y : Model d) :=
  arrow (F i j) (F j i) (readsAll f i j) (readsAll f j i) y

variable [Finite τ]

theorem all_valid_at (h : Reversible C) {z : ℂ} (hz : z ∈ (C.change i j).coord.source) :
    valid (F i j) (F j i) (readsAll f i j) (x, z) := by
  obtain ⟨ha,hi,hw,_⟩ := h i j z hz
  filter_upwards [ha.eventually_analyticAt, hi, hw, (C.move i j z hz).2,
    eventually_all.mpr (fun t => (f t).agree i j z hz)] with p hp he h₁ h₂ hf
  exact ⟨hp,(C.change i j).fst _,he,h₁,h₂,hf⟩

theorem all_left_near (h : Reversible C) :
    ∀ᶠ y in 𝓝 x, ∀ z ∈ tsupport (restrict y (C.weight i i)),
      z ∈ tsupport (restrict y (C.weight i j)) → z ∈ (changesAll f i j y).source := by
  apply on_overlap (P := fun p => p.2 ∈ (changesAll f i j p.1).source) (C.compact i)
  intro z hz hw
  have hc := C.left i j z hz hw
  obtain ⟨ha, _, _, hl⟩ := h i j z hc
  have ht := all_valid_at f i j h hc
  have hu : valid (F j i) (F i j) (readsAll f j i) ((F i j) (x, z)) := by
    rw [← to_slice _ _ _ _ ht]
    exact all_valid_at f j i h hl
  filter_upwards [eventually_eventually_nhds.mpr ht,
    ha.continuousAt.eventually (eventually_eventually_nhds.mpr hu)] with p hp hq
  exact ⟨hp,hq⟩

theorem common_plane (h : Reversible C) :
    ∀ᶠ y in 𝓝 x, ∃ (K : Plane.Cover ι) (g : τ → Plane.Field K),
      (∀ i j, K.weight i j = restrict y (C.weight i j)) ∧
      ∀ t i, (g t).val i = restrict y ((f t).val i) := by
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr
    (fun j => all_left_near f i j h)),eventually_all.mpr (unity_near C)] with y hy hu
  have hr (i j z) (hz : z ∈ (changesAll f i j y).source) :
      C.weight i j (y, z) = C.weight j j (y, changesAll f i j y z) ∧
      C.weight i i (y, z) = C.weight j i (y, changesAll f i j y z) ∧
      ∀ t, (f t).val i (y, z) = (f t).val j (y, changesAll f i j y z) := by
    have hv : valid (F i j) (F j i) (readsAll f i j) (y, z) := hz.1
    rw [show (y, changesAll f i j y z) = _ from to_slice _ _ _ _ hv]
    exact hv.self_of_nhds.2.2.2
  let K : Plane.Cover ι := {
    weight := fun i j => restrict y (C.weight i j)
    smooth := fun i j => (C.smooth i j).comp (contDiff_const.prodMk contDiff_id)
    compact := fun i => restrict_compact y (C.compact i)
    unity := hu
    change := fun i j => changesAll f i j y
    holomorphic := fun i j z hz =>
      (analytic (F i j) (F j i) (readsAll f i j) y hz.1).differentiableAt
    left := fun i j z hz => hy i j z hz.1 hz.2
    right := fun i j z hz => hy j i z hz.1 hz.2
    move := fun i j z hz => ⟨(hr i j z hz).1,(hr i j z hz).2.1⟩ }
  exact ⟨K,fun t => ⟨fun i => restrict y ((f t).val i),
    fun i => ((f t).smooth i).comp (contDiff_const.prodMk contDiff_id),
    fun i j z hz => (hr i j z hz).2.2 t⟩,fun _ _ => rfl,fun _ _ => rfl⟩

end FibreIntegral.Relative.Nearby

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
